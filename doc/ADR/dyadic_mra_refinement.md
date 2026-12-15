# ADR: Adaptive Dyadic / Mantissa Multi-Resolution Abstraction Refinement (`--refine-dyadic`)

* **Status:** Phases 0–5 Implemented & Verified (Branch: `feat/dyadic-mra-refinement`)
* **Primary Modules:** `src/solvers/refinement/`, `src/goto-checker/solver_factory.*`, `src/cbmc/cbmc_parse_options.cpp`
* **Companion Benchmark Repo:** `/home/scott/cbmc_examples` (X2C Model-Based Design vs. hand-coded C equivalence proofs)

---

## 1. Context & Problem Statement

Bit-precise bounded model checking and $k$-induction on embedded DSP / control software (such as X2C-generated fixed-point Q15/Q31 blocks, floating-point controllers, lookup/polynomial approximations, and `<math.h>` transcendentals) hit severe SAT/CNF bottlenecks in CBMC:

1. **Eager Bit-Blasting Blowup (`boolbvt` / `float_utilst`):**
   * IEEE-754 `float`/`double` operations (`+`, `-`, `*`, `/`, `fma`) bit-blast dynamic barrel shifters for mantissa alignment, leading-zero counters/normalizers, and round-to-nearest-even sticky-bit circuits. Chaining even a few operations in an inductive step or loop unrolling generates massive CNF formulas.
   * `<math.h>` library models in `src/ansi-c/library/math.c` avoid full bit-blasting only by hardcoding static, ultra-coarse over-approximations (e.g., `sin(x) in [-1, 1]` or quadrant sign bounds; `exp(x)` via a 0-mantissa-bit Schraudolph exponent bound with ~6% relative slack) that are far too imprecise for equivalence or tight control-envelope proofs.
   * Wide fixed-point multiplications/divisions (`(int32_t)a * (int32_t)b >> 15` or `/`) bit-blast full $N \times N$ multiplier/divider networks even when coarse MSB bounds suffice across most of the state space.

2. **Why Legacy `--refine-arithmetic` (`src/solvers/refinement/refine_arithmetic.cpp`) Falls Short:**
   `bv_refinementt` already implements a clean incremental SAT CEGAR loop (`prop_solve()` $\rightarrow$ `check_SAT()` / `check_UNSAT()`), variable freezing, and assumption-stack management, **but its arithmetic refinement heuristics are incomplete:**
   * **Integer `ID_mult` / `ID_div` / `ID_mod` (`refine_arithmetic.cpp:307-339`):** On `over_state == 0` (the very first spurious SAT witness), it immediately gives up and emits the full hardware `bv_utils.multiplier` / `divider`.
   * **Float Over-Approximation (`refine_arithmetic.cpp:222-271`):** Starts with `result_bv` 100% unconstrained, blocks at most `max_node_refinement = 5` *individual point pairs* `(op0 == o0 && op1 == o1) => (res == r)`, and then dumps the entire `float_utils` FPU circuit into CNF.
   * **Float Under-Approximation (`refine_arithmetic.cpp:412-422`):** The loop intended to progressively free top mantissa MSBs is disabled behind `#if 0`, causing `under_state == 1` to jump directly from 0 mantissa bits to all 23/52 mantissa bits free.
   * **Missing Operator & Math Coverage:** `convert_floatbv_fma` (`ID_floatbv_fma`) is not overridden in `bv_refinementt`, and `<math.h>` functions are expanded early by `link_to_library` into coarse `math.c` stubs before the solver ever sees them.
   * **MiniSat `SimpSolver` Interaction:** In `solver_factory.cpp:212-214`, `no_simplifier` is enabled for `refine-strings` but not for `refine` / `refine-arithmetic` / `refine-dyadic`, which can trigger MiniSat's `!isEliminated(var(ps[i]))` assertion on repeated `dec_solve` calls.

---

## 2. Decision: Opt-In `--refine-dyadic` Based on Multi-Resolution Analysis (MRA)

We introduce an opt-in solver mode **`--refine-dyadic`** (keeping legacy `--refine-arithmetic` intact for direct A/B/C benchmarking against default eager bit-blasting and legacy refinement).

### Core Mathematical Idea (Wavelet / Dyadic MRA Viewpoint)

Both two's-complement fixed-point integers and IEEE-754 floating-point numbers natively form **dyadic multi-resolution grids**:
* **Fixed-point (`signedbv` / `unsignedbv`, width $w$):** Fixing the top $j$ MSBs ($V_j$, Haar scaling subspace) partitions the domain into uniform dyadic intervals of width $2^{w-j}$, where the uninspected $w - j$ LSBs represent a bounded detail residual $\delta \in [0, 2^{w-j}-1]$.
* **IEEE-754 Floating-Point (`floatbv`):**
  $$x = (-1)^s \cdot 2^{e - \text{bias}} \cdot \left(1 + \sum_{i=1}^{p} m_i 2^{-i}\right)$$
  The **exponent $e$** directly indexes the **dyadic scale (octave $[2^j, 2^{j+1})$)**, and the **top $k$ mantissa bits** $m_1 \dots m_k$ index uniform dyadic translations within that octave. Fixing `(sign, exponent, top_k_mantissa)` defines an **exact closed IEEE-754 interval** $[x_{\text{lo}}, x_{\text{hi}}]$ (trailing mantissa bits `00..0` to `11..1`).

Instead of refining mantissa/bit precision **globally** across all inputs or bit-blasting FPU barrel-shifters:
1. **Localized Spatial Refinement ($W_{j,k}$ via Per-Operator Dyadic Trie):**
   When `check_SAT` detects that an operator's SAT witness `(x0, x1, y_sat)` violates concrete evaluation (`y_exact != y_sat`), we locate `(x0, x1)` inside that operator's dyadic cell tree:
   * If `(x0, x1)` lies in an unvisited region, emit a **coarse dyadic cell lemma** ($V_{j_0}$, e.g. sign + octave / `k = 0` mantissa bits).
   * If `(x0, x1)` lies inside an already-constrained cell at depth $k$, **split that cell locally** ($k \leftarrow k + \Delta k$, adding localized detail $W_{j,k}$ *only* where decision boundaries or thresholds demand accuracy, leaving smooth regions coarse).
2. **Comparator-Only CNF Lemmas (Zero Shifters / Multipliers):**
   For a dyadic input cell $C$, compute exact sound output bounds $[r_{\text{lo}}, r_{\text{hi}}]$ on the host in C++ (`bv_arithmetict` / `mp_integer` for integers; `ieee_floatt` with directed rounding `ROUND_TO_MINUS_INF` and `ROUND_TO_PLUS_INF` for floats) and emit:
   $$\text{in\_cell}_C(\text{operands}) \implies (r_{\text{lo}} \le \text{result\_bv} \le r_{\text{hi}})$$
   * `in_cell_C` is a pure conjunction of existing MSB/sign/exponent bit literals (**0 fresh gates**).
   * $r_{\text{lo}} \le \text{result\_bv} \le r_{\text{hi}}$ uses only linear comparators (`bv_utils.le` or `float_utils.rel`), completely avoiding multipliers and `symfpu` barrel-shifters.
3. **1D Unary `<math.h>` Completeness Without Bit-Blasted Circuits (Phase 3):**
   For unary `<math.h>` functions (`sin`, `sinf`, `cos`, `cosf`, `exp`, `expf`, `log`, `logf`, `sqrt`, `sqrtf`, `atan`, `atanf`), a 1D dyadic cell over `(sign, exponent, top_k_mantissa)` shrinks by $2^{-\Delta k}$ per local split and reaches **width = 1 single IEEE-754 float (1 ULP exact point)** at $k = p$ ($k = 23$ for `float`, $k = 52$ for `double`). Thus 1D dyadic MRA refinement is **both sound and complete without ever constructing a transcendental logic circuit**.

---

## 3. CLI Surface & Option Plumbing

Register in `src/goto-checker/solver_factory.h` (`SOLVER_OPTIONS` and `HELP_SOLVER`) and parse in `solver_factory.cpp`:

* `--refine-dyadic`: Enable adaptive dyadic/mantissa MRA refinement in `bv_refinementt` (sets `refine = true`, `refine_dyadic = true`).
* `--dyadic-initial-bits <n>`: Initial MSB / mantissa prefix depth $k_0$ on first cell hit (default: `0` for float mantissa = pure `(sign, exponent)` octave; `3` for integer MSBs).
* `--dyadic-step-bits <n>`: Number of MSB / mantissa bits added per local cell split $\Delta k$ (default: `3`).
* `--max-dyadic-splits <n>`: Maximum local cell splits per binary operator before falling back to the exact bit-blasted operator circuit (default: `64`; unary math functions refine all the way to $k = p$ without circuit fallback).

This allows clean 3-way benchmarking on identical `.c` harnesses:
1. `cbmc harness.c` (baseline eager bit-blasting)
2. `cbmc harness.c --refine-arithmetic` (legacy point-blocking refinement)
3. `cbmc harness.c --refine-dyadic` (adaptive dyadic MRA refinement)

---

## 4. Phased Implementation Plan

### Phase 0: Build Setup, `SimpSolver` Guard, CLI Flags, & Benchmark Skeleton
* [x] **0.1 Fast C++ Build:** Configure Ninja build without JBMC:
  ```bash
  cmake -S . -B build -G Ninja -DCMAKE_BUILD_TYPE=Release -DWITH_JBMC=OFF
  ninja -C build cbmc unit goto-cc goto-instrument
  ```
* [x] **0.2 `SimpSolver` Safety Guard:** In `src/goto-checker/solver_factory.cpp` (`get_sat_solver`, ~line 212), include `options.get_bool_option("refine") || options.get_bool_option("refine-arithmetic") || options.get_bool_option("refine-dyadic")` in `no_simplifier` so MiniSat's variable-elimination preprocessor cannot assert on incremental refinement clauses.
* [x] **0.3 CLI Plumbing:** Add `--refine-dyadic`, `--dyadic-initial-bits`, `--dyadic-step-bits`, and `--max-dyadic-splits` to `solver_factory.h`, `solver_factory.cpp`, and `bv_refinementt::configt` (`src/solvers/refinement/bv_refinement.h`).
* [x] **0.4 Baseline Test Targets:** Create Catch2 unit test file `unit/solvers/refinement/dyadic_refinement.cpp` and regression folder `regression/cbmc/dyadic_refinement/`.

### Phase 1: Fixed-Point / Integer Dyadic Refinement (`signedbv` & `unsignedbv`)
* **Files:**
  * New: `src/solvers/refinement/dyadic_interval.h` & `src/solvers/refinement/dyadic_interval.cpp`
  * Edit: `src/solvers/refinement/bv_refinement.h`, `src/solvers/refinement/refine_arithmetic.cpp`
* [x] **1.1 Dyadic Prefix & Interval Math (`dyadic_interval.*`):**
  * Given a `w`-bit `mp_integer` concrete witness and prefix depth $j \in [1, w]$, compute:
    * The conjunction literal `in_box` matching the top $j$ MSBs of `bvt` (treating the sign bit as bit $w-1$ so signed intervals never straddle the two's-complement wrap boundary between $+2^{w-1}-1$ and $-2^{w-1}$).
    * Exact mathematical min/max bounds `[lo, hi]` over $x_0 \in [L_0, U_0],\; x_1 \in [L_1, U_1]$ for `ID_mult`, `ID_div` (when $0 \notin [L_1, U_1]$), and `ID_mod`.
    * **Two's-complement wrap check:** Verify whether `[min_prod, max_prod]` fits within $[ -2^{w-1}, 2^{w-1}-1 ]$ (signed) or $[0, 2^w - 1]$ (unsigned). In widened C fixed-point arithmetic (e.g., `(int32_t)q15_a * (int32_t)q15_b`), products *never* wrap 32 bits! If a cell's products *do* straddle wraparound, either split one level finer or emit modulo-valid disjunctive bounds / fallback if at max splits.
* [x] **1.2 Per-Operator Dyadic Cell Map in `approximationt`:**
  * Track `(depth_j0, prefix0, depth_j1, prefix1) -> current_depth` per `approximationt` when `config_.refine_dyadic` is active.
  * In `check_SAT`, replace the `over_state == 0` immediate multiplier fallback with local dyadic cell emission and progressive zooming ($j \leftarrow \min(w, j + \text{step})$), falling back to `bv_utils.multiplier`/`divider` only if total splits on that node exceed `max_dyadic_splits`.
* [x] **1.3 Conflict-Driven Integer Under-Approximation (`check_UNSAT`):**
  * Only widen zeroed bits on operands whose under-approximation assumptions actually appear in `prop.is_in_conflict(...)`.

### Phase 2: IEEE-754 Floating-Point Scale + Mantissa MRA Refinement (`floatbv`)
* **Files:** `src/solvers/refinement/dyadic_interval.*`, `src/solvers/refinement/bv_refinement.h`, `src/solvers/refinement/refine_arithmetic.cpp`
* [x] **2.1 Fix & Enable Mantissa MSB Under-Approximation (`check_UNSAT`):**
  * Under `config_.refine_dyadic`, replace the disabled `#if 0` block in `refine_arithmetic.cpp:415-421` with conflict-driven MSB-first mantissa freeing: inspect which operand's zeroed mantissa literals are in `prop.is_in_conflict(...)`, and free the next `dyadic_step_bits` most-significant mantissa bits (`fraction[fraction.size() - 1 - i]`) only on conflicting operands.
* [x] **2.2 Directed-Rounding IEEE-754 Dyadic Cell Bounds (`check_SAT`):**
  * Handle `ID_floatbv_plus`, `ID_floatbv_minus`, `ID_floatbv_mult`, `ID_floatbv_div`, **and override `convert_floatbv_fma` (`ID_floatbv_fma`)**.
  * Classify witness encodings first:
    * If witness involves `NaN` or `±Inf` (or `±0.0` special sign rules), emit exact special-case classification lemma for that boundary class.
    * For finite normals/subnormals, extract `(sign, exponent, top_k_mantissa)` defining exact closed IEEE-754 intervals $[x_{0,\text{lo}}, x_{0,\text{hi}}]$, $[x_{1,\text{lo}}, x_{1,\text{hi}}]$.
    * Compute `[r_lo, r_hi]` via `ieee_floatt` (`src/util/ieee_float.h`):
      * If rounding mode is constant in the current SAT assignment, condition the lemma on the rounding-mode equality literal (if non-constant expression) and evaluate the interval corners under that rounding mode (plus `ROUND_TO_MINUS_INF` / `ROUND_TO_PLUS_INF` safety envelope so interior rounding monotony holds strictly!).
      * Note: If the result interval can produce `NaN` (e.g., `0.0 / 0.0` or `+Inf + -Inf`), split or handle separately; if it overflows to `+Inf`/`-Inf`, `ieee_floatt` naturally yields `±Inf` endpoints which `float_utils.rel(..., LE)` handles soundly.
  * Emit `in_dyadic_float_cell => (r_lo <= res && res <= r_hi)` using `float_utils.rel` comparators (zero barrel-shifters!).
  * On repeat hits in the same cell, refine $k \leftarrow \min(p, k + \text{dyadic\_step\_bits})$.

### Phase 3: Unary `<math.h>` Transcendental Dyadic Refinement (1D MRA to 1-ULP Completeness)
* **Why Critical:** `link_to_library` normally links `src/ansi-c/library/math.c`, replacing calls like `sinf(x)` or `expf(x)` with coarse `nondet` stubs *before* `goto-symex` and `bv_refinementt` ever run. Furthermore, `src/ansi-c/library/math.c` is actively modified upstream (PRs `#8743`, `#9727`, `#9728`), so we want **zero edits to `math.c`**.
* **Clean Architecture (Zero `math.c` Conflicts):**
  * [x] **3.1 Pre-Library GOTO Lowering Behind `--refine-dyadic`:**
    * Create `src/solvers/refinement/ lower_dyadic_math.h` / `.cpp` (or in `src/goto-programs/`) and invoke it in `cbmc_parse_optionst::process_goto_program` (`src/cbmc/cbmc_parse_options.cpp`, right **before** `link_to_library` at line ~909) **only when `options.get_bool_option("refine-dyadic")` is true**.
    * Rewrite calls `lhs = fn(arg)` where `fn` has no user-defined body in `goto_model` and matches standard `<math.h>` unary functions (`sin`, `sinf`, `cos`, `cosf`, `exp`, `expf`, `log`, `logf`, `sqrt`, `sqrtf`, `atan`, `atanf`) into an assignment `lhs = function_application_exprt(mathematical_function_symbol, {arg})` (using CBMC's native `ID_function_application` IR node, `src/util/mathematical_expr.h`).
    * Because those calls are rewritten before `link_to_library`, `link_to_library` will not pull in `math.c`'s coarse `nondet` bodies for them, and `goto-symex` will propagate `ID_function_application` cleanly through SSA!
  * [x] **3.2 1D Dyadic MRA Solver Hook in `bv_refinementt`:**
    * Override `convert_bitvector` (or `convert_function_application`) in `bv_refinementt` to intercept `ID_function_application` for `__CPROVER_dyadic_math_*` symbols and register a 1-operand `approximationt`.
    * Implement rigorous interval evaluators for `[x_lo, x_hi]` on each supported unary math function:
      * Handle monotone segments (`exp`, `log`, `sqrt`, `atan`) directly from endpoints with outward 1-ULP/MPFR/long-double safety padding (`std::nextafter` outward by $\ge 1$ ULP from higher-precision `long double` evaluation guarantees soundness for `float`, and outward 2-ULP / `<fenv.h>` `fesetround` `long double` or range-reduced extrema checking handles `sin`/`cos` local extrema $\pm 1$ whenever $k\pi/2 \in [x_{\text{lo}}, x_{\text{hi}}]$!).
    * Refine 1D `(sign, exponent, top_k_mantissa)` cells on demand all the way to $k = p$ (`x_lo == x_hi`), giving **bit-accurate/1-ULP verification of transcendental C code with zero bit-blasted FPU/CORDIC circuits**.

### Phase 4: Telemetry, Differential Soundness Audit, & X2C Integration Benchmarks
* [x] **4.1 Solver Telemetry:** Log dyadic refinement statistics in `bv_refinement_loop.cpp` (`log.statistics()`):
  * Number of approximated ops (int/fixed, float binary/FMA, unary math)
  * Total dyadic cells emitted & max mantissa/MSB depth reached
  * Number of operators solved purely via dyadic MRA cells vs. fallback to full circuits
* [x] **4.2 Differential Soundness Suite:**
  * Run Catch2 unit tests (`./build/bin/unit "[dyadic]"`) testing corner cases: `-0.0`, `+0.0`, subnormals, `NaN`, `±Inf`, negative odd/even quadrants, signed two's-complement boundaries, and `sin`/`cos` stationary points ($\pm \pi/2$).
  * Cross-check SAT/UNSAT verdicts on `regression/cbmc/dyadic_refinement/*` against default eager `--floatbv` and `--z3 --fpa`: **zero verdict discrepancies allowed**.
* [x] **4.3 Companion X2C Benchmark Validation (`/home/scott/cbmc_examples`):**
  * Test the newly built `~/cbmc/build/bin/cbmc --refine-dyadic` directly against `/home/scott/cbmc_examples` proofs (including complex X2C MBD vs. hand-code harnesses) and record wall-clock time, CNF clause count, and refinement iterations vs. standard `cbmc` and `cbmc --refine-arithmetic`.

---

## 5. Upstream Merge-Safety Guardrails

To keep rebasing onto `diffblue/cbmc` `develop` effortless:
1. **Do NOT edit `src/solvers/floatbv/float_bv.*` or `src/solvers/floatbv/float_utils.*`** (heavy ongoing upstream activity in PRs `#9754`–`#9775`). Reuse their public methods (`float_utilst::rel`, `ieee_floatt`) from `src/solvers/refinement/`.
2. **Do NOT edit `src/ansi-c/library/math.c`** (active upstream PRs `#8743`, `#9727`, `#9728`). Use the Phase 3.1 pre-library `ID_function_application` pass gated strictly on `--refine-dyadic`.
3. **Do NOT edit root `AGENTS.md` or `.gitignore`**.
4. Follow `CODING_STANDARD.md` (run `clang-format` on touched files in `src/solvers/refinement/` and `src/goto-checker/`).

---

## 6. Verification & Benchmark Summary

### Unit & Regression Verification
* Catch2 unit tests (`./build/bin/unit "[dyadic]"`): **10 test cases / 14,416,341 assertions passed**.
* Regression suite (`regression/cbmc/dyadic_refinement/`): **15/15 tests passed** (`int_*`, `float_*`, `math_*`, `test.desc`).
* Legacy refinement regression checks (`Array_UF1`–`Array_UF5`, `cbmc-library/__fpclassify`): **7/7 passed**.
* Differential soundness (`default` vs `--refine-dyadic` vs `--z3 --fpa` across all 10 non-transcendental `.c` cases): **0 verdict discrepancies** (`float_ops.c` timed out at 20s under `--z3 --fpa`, matched `SUCCESS` on `default` and `--refine-dyadic`).

### 3-Way A/B/C Benchmarks (`/home/scott/cbmc_examples` X2C Proofs & Transcendental Suite)

| Benchmark | `default` | `--refine-arithmetic` | `--refine-dyadic` | Dyadic Telemetry |
|---|---|---|---|---|
| `blinky_01_init` | SUCCESS (0.21s) | SUCCESS (0.19s) | SUCCESS (0.19s) | - |
| `blinky_02_osc_startup` | SUCCESS (1.12s) | SUCCESS (1.15s) | SUCCESS (1.12s) | - |
| `blinky_03_osc_cycle` | SUCCESS (20.46s) | SUCCESS (20.03s) | SUCCESS (19.89s) | - |
| `blinky_04_led_inductive` | SUCCESS (0.43s, 43,624c) | SUCCESS (0.55s, 32,830c, 34 it) | SUCCESS (0.58s, 41,044c, 77 it) | `int=1, cells=64, fallback=1` |
| `blinky_05_master_inductive` | SUCCESS (0.54s, 72,562c) | SUCCESS (0.66s, 56,599c, 34 it) | SUCCESS (0.73s, 69,575c, 77 it) | `int=1, cells=64, fallback=1` |
| `blinky_06_hand_ub_strict` | SUCCESS (0.05s, 6,689c) | SUCCESS (0.04s, 6,689c, 1 it) | SUCCESS (0.04s, 6,689c, 1 it) | `int=0, cells=0` |
| `math_sin_cos.c` | FAIL (0.18s, coarse stub) | FAIL (0.16s, coarse stub) | **SUCCESS (0.27s, 78 it)** | `math=4, cells=162, pure_dyadic=4` |
| `math_exp_log.c` | FAIL (0.55s, coarse stub) | FAIL (0.79s, coarse stub) | **SUCCESS (0.11s, 46 it)** | `math=3, cells=70, pure_dyadic=3` |
| `math_sqrt_atan.c` | FAIL (0.48s, coarse stub) | FAIL (0.45s, coarse stub) | **SUCCESS (0.30s, 111 it)** | `float=1, math=2, cells=207, pure_dyadic=3` |
| `math_identities.c` | FAIL (0.30s, coarse stub) | FAIL (0.22s, coarse stub) | **SUCCESS (4.98s, 151 it)** | `float=5, math=3, cells=583, pure_dyadic=3` |

---

## 7. Phase 5: Multi-Operator Performance Optimization Pass

### Measured Baseline (Independent Audit)

| Benchmark | Expected | Eager (`default`) | `--refine-arithmetic` | `--refine-dyadic` | Notes |
|---|---:|---:|---:|---:|---|
| `1_sinf_tight_bound` (`x in [0.5, 1.0]`) | SUCCESS | FAIL (0.09s) | FAIL (0.09s) | **SUCCESS (0.07s)** | Proves what CBMC couldn't |
| `3_expf_tight_2pct` (`x in [0.0, 1.0]`) | SUCCESS | FAIL (0.19s) | FAIL (0.16s) | **SUCCESS (3.54s)** | Beats `math.c` 6% slack |
| `6_float_controller_fma` (`fmaf + atanf`) | SUCCESS | FAIL (0.24s) | FAIL (0.19s) | **SUCCESS (0.37s)** | Proves what CBMC couldn't |
| `5_double_sqrt_bound` (`x in [4, 16]`) | SUCCESS | SUCCESS (0.77s) | SUCCESS (0.52s) | **SUCCESS (0.08s)** | **9.6× faster** than eager |
| `H1_double_mult_chain_4var` (`(a*b)*(c*d)/(a+b+c+d)`) | SUCCESS | **SUCCESS (1.49s)** | SUCCESS (4.69s) | SUCCESS (2.74s) | 428 cells, 3 fallbacks, 98 it |
| `H4_double_fma_3stage_filter` (3-stage `double` FMA) | SUCCESS | **SUCCESS (0.64s)** | SUCCESS (0.59s) | SUCCESS (1.00s) | Multi-op regression |
| `D10_double_10tick_iir` (10-tick `double` IIR loop) | SUCCESS | **SUCCESS (4.99s)** | SUCCESS (4.43s) | TIMEOUT (>25s) | Multi-op regression |
| `4_double_poly_bound` (`((x-3)*x+2)*x+5`) | SUCCESS | **SUCCESS (1.23s)** | SUCCESS (1.19s) | SUCCESS (5.62s) | Multi-op regression |
| `blinky_05_master_inductive` (X2C) | SUCCESS | **SUCCESS (0.54s)** | SUCCESS (0.66s) | SUCCESS (0.73s) | 64 splits before fallback |

### Root Causes Identified

1. **Coarse exponent prefixes skipped on binary/ternary `floatbv` (`src/solvers/refinement/refine_arithmetic.cpp:413-434`):**
   Unlike 1D `<math.h>` (which starts at `prefix_bits = 1` via `make_float_prefix_cell` and steps through exponent bits before mantissa bits), binary/ternary `floatbv` jumps straight to `make_float_dyadic_cell(..., k=0)`, fixing all 8 or 11 exponent bits at once (up to $2048 \times 2048 \approx 4.2\text{M}$ octave pairs in `double`).
2. **Simultaneous downstream refinement on unconstrained intermediates (`src/solvers/refinement/bv_refinement_loop.cpp:148-149` and `refine_arithmetic.cpp:1095-1155`):**
   Because `add_approximation` pushes the parent `approximationt` onto `approximations` *before* calling `convert_bv()` on its operands, `approximations` is stored in **reverse topological order** (downstream parents first, upstream leaves last). Refining all spurious operators in one `check_SAT()` pass causes downstream ops (e.g., `t1 * t2`) to burn all 64 splits on unreachable garbage exponents (`1e+200`, `1e-100`) before upstream ops (`t1 = a * b`) are constrained, forcing full circuit fallback.
3. **Under-approximation drag on UNSAT proofs (`src/solvers/refinement/refine_arithmetic.cpp:850-1079`):**
   `initialize()` forces all operand bits to `0` and `check_UNSAT()` frees only `dyadic_step_bits = 3` bits per round, causing up to 17–18 wasted sequential UNSAT solver calls on `double` proofs even after the over-approximation has already proven the property.
4. **Secondary limits:**
   * `blinky_04`/`05` spends 64 splits on exact bit-identity integer multiplies before falling back.
   * `src/solvers/refinement/dyadic_interval.cpp:939-947` caps `double` `sin`/`cos` non-point interval bounds at `|x| <= 256.0`.

### Actionable Tasks

* [x] **5.1 Coarse Exponent-Prefix Start for Binary/Ternary `floatbv`:** Updated `dyadic_cell_keyt` to key on per-operand `depths`, added comparator-encoded closed `FINITE_INTERVAL` cells and the canonical multi-resolution `make_float_ladder_cell` ladder (`src/solvers/refinement/dyadic_interval.*`), and wired coarse-to-fine + greedy per-operand binary-search coarsening with level-0 enclosure seeding in `src/solvers/refinement/refine_arithmetic.cpp`.
* [x] **5.2 Upstream-First (Topological) Refinement Gating in `check_SAT()`:** Added `convert_bv` dependency tracking and Kahn topological sorting (`bv_refinement.h`, `refine_arithmetic.cpp`, `bv_refinement_loop.cpp`) with two-pass `check_SAT()`: Pass 1 propagates coarse coverage (`!is_witness_covered`) in topological order with tainting; Pass 2 refines spurious covered ops without taint starvation.
* [x] **5.3 Remove Under-Approximation Drag on UNSAT Proofs:** Disabled operand zero-clamping under-approximation by default for `--refine-dyadic` in `initialize()`, exposing opt-in `--dyadic-underapprox` (`solver_factory.*`, `bv_refinement.h`).
* [x] **5.4 Adaptive Early-Fallback Heuristic:** Tracked `full_depth_splits` and `deep_splits` (using `max_nonconst` depth/level so per-operand coarsening cannot bypass caps) with early circuit fallback in `refine_arithmetic.cpp`.
* [x] **5.5 (Stretch) Widen `double` `sin`/`cos` Non-Point Range Beyond `|x| > 256`:** Widened `trig_ld_limit` to `1e6L` on `>=64`-bit `long double` platforms with `std::sin`/`std::cos` endpoint folding and 2-ULP outward `double` padding in `dyadic_interval.cpp` (`math_wide_trig.c` verified in `0.06s` at `4` iterations / `3` cells).
* [x] **5.6 Verification & Performance Gate:**
  * Catch2 unit tests (`./build/bin/unit "[dyadic]"`): **11/11 test cases / 14,423,413 assertions passed**.
  * Regression suite (`regression/cbmc/dyadic_refinement/`): **22/22 passed** (15 existing + 7 new Phase 5 benchmarks/tests); `Array_UF1`–`Array_UF5`: **5/5 passed**.
  * Differential soundness (`default` vs `--refine-dyadic` vs `--refine-dyadic --dyadic-underapprox` across all 16 non-transcendental `.c` tests; plus `--z3 --fpa` 20s-bounded check): **0 verdict discrepancies**.

### Post-Phase-5 Verified 3-Way Benchmark Results

| Benchmark | `default` | `--refine-arithmetic` | `--refine-dyadic` | Dyadic Telemetry |
|---|---|---|---|---|
| `double_mult_chain_4var.c` (`H1`) | SUCCESS (2.53s) | SUCCESS (2.37s, 24 it) | **SUCCESS (0.75s, 35 it)** | `float=7, cells=165, pure_dyadic=7, fallback=0` (**3.4× faster**) |
| `double_fma_3stage.c` (`H4`) | SUCCESS (0.41s) | SUCCESS (0.58s, 14 it) | **SUCCESS (0.16s, 10 it)** | `float=6, cells=15, pure_dyadic=6, fallback=0` (**2.6× faster**) |
| `double_iir_10tick.c` (`D10`) | SUCCESS (2.77s) | SUCCESS (3.74s, 109 it) | **SUCCESS (0.50s, 71 it)** | `float=30, cells=118, pure_dyadic=30, fallback=0` (**5.5× faster**) |
| `double_poly_bound.c` | SUCCESS (0.68s) | SUCCESS (0.49s, 15 it) | **SUCCESS (0.59s, 38 it)** | `float=5, cells=168, pure_dyadic=5, fallback=0` (**1.15× faster**) |
| `double_poly_bug_sat.c` | FAIL (0.83s) | FAIL (0.52s, 14 it) | FAIL (5.86s, 101 it) | `float=5, cells=320, fallback=5` |
| `u64_div_bug_sat.c` | FAIL (0.08s) | FAIL (0.05s, 1 it) | FAIL (0.07s, 1 it) | `int=1, cells=41, fallback=1` |
| `math_sin_cos.c` | FAIL (0.17s) | FAIL (0.15s, 1 it) | **SUCCESS (0.19s, 52 it)** | `math=4, cells=159, pure_dyadic=4, fallback=0` |
| `math_exp_log.c` | FAIL (0.54s) | FAIL (0.76s, 1 it) | **SUCCESS (0.10s, 26 it)** | `math=3, cells=60, pure_dyadic=3, fallback=0` |
| `math_sqrt_atan.c` | FAIL (0.48s) | FAIL (0.46s, 7 it) | **SUCCESS (0.45s, 111 it)** | `float=1, math=2, cells=230, pure_dyadic=2, fallback=1` |
| `math_identities.c` | FAIL (0.30s) | FAIL (0.20s, 10 it) | **SUCCESS (3.06s, 126 it)** | `float=5, math=3, cells=553, pure_dyadic=3, fallback=5` |
| `math_wide_trig.c` | FAIL (0.09s) | FAIL (0.09s, 1 it) | **SUCCESS (0.06s, 4 it)** | `math=1, cells=3, pure_dyadic=1, fallback=0` |
| `blinky_05_master_inductive` (X2C) | SUCCESS (0.52s) | SUCCESS (0.66s, 34 it) | SUCCESS (0.57s, 19 it) | `int=1, cells=17, fallback=1` (down from 0.73s / 64 cells) |
