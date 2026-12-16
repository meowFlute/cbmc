# ADR: Adaptive Dyadic / Mantissa Multi-Resolution Abstraction Refinement (`--refine-dyadic`)

* **Status:** Phases 0–6 Implemented & Verified (Branch: `feat/dyadic-mra-refinement`)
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
   * **MiniSat `SimpSolver` Interaction:** Previously, `no_simplifier` was tested for `refine` / `refine-arithmetic` / `refine-dyadic` in `solver_factory.cpp:212`, but disabling the SAT preprocessor causes severe (~10×) slowdowns on large data-movement/array proofs with zero or sparse arithmetic refinement. Because `bv_refinementt` freezes all operand, result, rounding-mode, lazy-array, and assumption literals before solving (`refine_arithmetic.cpp`, `refine_arrays.cpp`, `prop_conv_solver.cpp`), keeping `SimpSolver` enabled (matching upstream commit `4648353784`) is both safe and fast.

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
* [x] **0.2 `SimpSolver` Safety & Performance Guard:** Audited `src/solvers/refinement/` (`add_approximation`, `freeze_lazy_constraints`, `prop_conv_solvert::push`/`handle`) to confirm all literals referenced across incremental refinement rounds are frozen, and removed the blanket `no_simplifier` guard for `refine`, `refine-arithmetic`, and `refine-dyadic` in `src/goto-checker/solver_factory.cpp` (matching upstream commit `4648353784`). Only `refine-strings` keeps `no_simplifier`.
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

---

## 8. Phase 6: Mathematical Frontiers & Final PR Polish — Detailed Implementation Blueprint

> **Instructions for Implementer / Orchestrator:**
> 1. **Preserve Working-Tree Changes:** The working tree currently contains verified uncommitted improvements on top of `0cdbcd4896` (removal of `no_simplifier` guard, `propt::set_one_shot_simplifier()` in `satcheck_minisat2.*`, `±2^k` float dilation bypass, cost-aware `compute_effective_max_splits`, and UC1/UC2/UC3 regressions). **Do NOT `git checkout` or discard any existing working-tree changes.**
> 2. **Execute Incrementally:** Complete Tasks **6.1 → 6.2 → 6.3 → 6.4 → 6.5** in order. Compile (`ninja -C build cbmc unit`) and run `./build/bin/unit "[dyadic]"` after **every individual task** before proceeding to the next.
> 3. **Keep the C++ Diff Crisp:** Modify **only** existing files in `src/solvers/refinement/`, `src/goto-programs/lower_dyadic_math.*`, `unit/solvers/refinement/dyadic_refinement.cpp`, `regression/cbmc/dyadic_refinement/`, and this ADR. Do **not** touch `float_bv.*`, `float_utils.*`, `math.c`, `AGENTS.md`, or `.gitignore`.

---

### Task 6.1: 1st-Order Shift-and-Add Piecewise-Linear Wavelet Envelopes ($M=2$ Vanishing Moments, $O(2^{-2j})$ Convergence)

#### Motivation
0th-order Haar intervals ($M=1$ vanishing moment) approximate sloped functions by flat boxes with vertical thickness $O(\|f'\|_\infty 2^{-j})$. Proving global curved properties like $\sin^2(x) + \cos^2(x) \in [0.95, 1.05]$ over $[-\pi, \pi]$ or tight `expf(x)` bounds requires hundreds of tiny Haar cells. Upgrading 1D `<math.h>` sub-octave cells to **1st-order piecewise-linear ("hat" / Faber–Schauder) wavelets** using **2-term shift-and-add dyadic slopes** achieves quadratic $O(\|f''\|_\infty 2^{-2j})$ convergence using **at most 1–2 ripple-carry integer adders and 0 multipliers/barrel-shifters**.

#### Exact Mathematical Specification (100% Soundness Invariant)

Apply **only** inside `compute_unary_math_bounds(dyadic_math_opt op, const float_dyadic_cellt &cell)` when **all** of the following hold:
1. `cell.cell_class == float_cell_classt::FINITE_NONZERO` and `cell.prefix_bits >= 1 + spec.e + 2` (single fixed input sign $s_x$ and single biased input exponent $E_x \in [1, 2^e - 2]$).
2. Let $f = \text{spec.f}$ ($23$ for `float`, $52$ for `double`) and $s = f - \text{cell.depth}$. Require $s \ge 4$ (so cell width $U = 2^s - 1 \ge 15$ ULPs; smaller cells are already near-point).
3. The already-computed 0th-order Haar bound `haar_bound` has `haar_bound.kind == float_boundt::kindt::INTERVAL`, `!haar_bound.may_be_nan`, and **both `haar_bound.lo` and `haar_bound.hi` are finite normal floats sharing the exact same sign bit $s_y$ and the exact same normal biased exponent $E_y \in [1, 2^e - 2]$** (`!lo.is_zero() && !hi.is_zero() && !lo.is_NaN() && !lo.is_infinity() && !hi.is_infinity()`, raw biased exponent `(lo.pack() >> f) & ((1 << e) - 1)` equals `(hi.pack() >> f) & ((1 << e) - 1)` and is in `[1, (1 << e) - 2]`).

When (1)–(3) hold:
* **Exact Integer Parameterization of the Cell:**
  * Let `step = power(2, s)` ($2^s$) and `raw_base = (raw_witness_or_cell_base / step) * step` (note: in `make_float_prefix_cell`, `cell.key` is `raw_value / step`, so `raw_base = cell.key * step`!).
  * Every float in `cell` has raw bit-pattern `raw_base + u` for unsigned integer $u \in [0, U]$ ($U = 2^s - 1$), where in CNF `u` is **literally the bottom $s$ wire literals `op0_bv[0 .. s-1]` (0 gates!)**.
  * Note on sign $s_x$: when $s_x = 0$ (`raw_base < 2^(w-1)`), $x(0) = \text{cell.lo}$ and $x(U) = \text{cell.hi}$, so $\Delta_x = \frac{dx}{du} = +2^{E_x - \text{bias} - f}$. When $s_x = 1$ (`raw_base >= 2^(w-1)`), `raw_base + 0` has smaller magnitude ($\text{cell.hi}$, closer to 0) and `raw_base + U` has larger magnitude ($\text{cell.lo}$, more negative), so $x(0) = \text{cell.hi}$, $x(U) = \text{cell.lo}$, and $\Delta_x = \frac{dx}{du} = -2^{E_x - \text{bias} - f}$. Always unpack `x_u0` from `raw_base` and `x_uU` from `raw_base + U` directly so there is zero ambiguity!
  * Every float $y$ in the output octave $(s_y, E_y)$ has unsigned $f$-bit mantissa $M_y \in [0, 2^f - 1]$ (`float_utils.get_fraction(result_bv)`), with real value $(-1)^{s_y} y = 2^{E_y - \text{bias}} (1 + M_y \cdot 2^{-f})$ and output ULP $\Delta_y = 2^{E_y - \text{bias} - f} > 0$.
  * Define the continuous output mantissa coordinate in `long double`:
    $$g(u) = \frac{(-1)^{s_y} f(x(u)) - 2^{E_y - \text{bias}}}{\Delta_y} = \operatorname{ldexpl}\!\left((-1)^{s_y} f(x(u)) - \operatorname{ldexpl}(1.0\text{L},\; E_y - \text{bias}),\; f - (E_y - \text{bias})\right)$$
    and its first derivative with respect to $u$:
    $$g'(u) = \frac{(-1)^{s_y} \Delta_x}{\Delta_y} f'(x(u))$$
    where exact analytical derivatives $f'(x)$ in `long double` are:
    * `SIN`: $\cos(x)$, `COS`: $-\sin(x)$, `TAN`: $1 + \tan^2(x) = 1 / \cos^2(x)$
    * `EXP`: $\exp(x)$, `LOG`: $1 / x$, `SQRT`: $1 / (2\sqrt{x})$
    * `ATAN`: $1 / (1 + x^2)$, `ASIN`: $1 / \sqrt{1 - x^2}$, `ACOS`: $-1 / \sqrt{1 - x^2}$
    *(For `ASIN`/`ACOS`, skip linear bound if $|x(0)| > 0.9999\text{L}$ or $|x(U)| > 0.9999\text{L}$ where $f'$ diverges near $\pm 1$; for `SIN`/`COS`/`TAN`, skip linear bound if $\max(|x(0)|, |x(U)|) > \text{trig\_ld\_limit}$.)*

* **2-Term Shift-and-Add Slope Selection (`Q = 4`, denominator $16$):**
  * Compute secant slope $\alpha = (g(U) - g(0)) / \text{static\_cast<long double>}(U)$.
  * Pick integer $q$ from the allowed 2-bit-sparse signed set:
    `ALLOWED_Q = {-64, -48, -32, -24, -16, -12, -8, -6, -4, -3, -2, -1, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64}`
    minimizing $|\alpha - (q / 16.0\text{L})|$. If $|\alpha| < 1.0\text{L} / 32.0\text{L}$ (nearly horizontal), skip linear bound (Haar is already tight).

* **Constant-Sign $g''(u)$ Convex/Concave Secant–Tangent Residual Bound:**
  * Define $R(u) = g(u) - (q / 16.0\text{L}) \cdot u$ and $R'(u) = g'(u) - (q / 16.0\text{L})$.
  * Because $x(u)$ stays strictly one-signed and $f(x(u))$ stays strictly one-signed (inside normal octave $(s_y, E_y)$), $R''(u) = g''(u) = \frac{(-1)^{s_y}(\Delta_x)^2}{\Delta_y} f''(x(u))$ has **strictly constant sign** on $[0, U]$:
    * `EXP`: $\operatorname{sgn}(f'') = +1$
    * `LOG`, `SQRT`: $\operatorname{sgn}(f'') = -1$
    * `ATAN`: $\operatorname{sgn}(f'') = (s_x == 0) ? -1 : +1$
    * `SIN`, `COS`: $f'' = -f \implies \operatorname{sgn}(f'') = (s_y == 0) ? -1 : +1$
    * `TAN`: $f'' = 2\tan\sec^2 \implies \operatorname{sgn}(f'') = (s_y == 0) ? +1 : -1$
    * `ASIN`: $\operatorname{sgn}(f'') = (s_x == 0) ? +1 : -1$
    * `ACOS`: $\operatorname{sgn}(f'') = (s_x == 0) ? -1 : +1$
    * Multiply $\operatorname{sgn}(f'')$ by $((-1)^{s_y} == +1 ? +1 : -1)$ to obtain `concavity_sign` $= \operatorname{sgn}(R'') \in \{+1, -1\}$.
  * Evaluate $R_0 = R(0)$, $R_U = R(U)$, $R_{\text{mid}} = R(U / 2.0\text{L})$, $dR_0 = R'(0)$, $dR_U = R'(U)$.
  * Compute derivative roundoff guard $\epsilon_d = 10^{-13}\text{L} \cdot (1.0\text{L} + |g'(0)| + |g'(U)|) \cdot U$.
  * **If `concavity_sign > 0` ($R$ convex on $[0, U]$):**
    * If $dR_0 > dR_U + 10^{-11}\text{L}$ (numerical noise dominates tiny curvature), skip linear bound.
    * $R_{\max} = \max(R_0, R_U)$.
    * Lower tangent intersection: let $d_0 = dR_0 - 10^{-13}\text{L}(1 + |g'(0)|)$ and $d_U = dR_U + 10^{-13}\text{L}(1 + |g'(U)|)$:
      * If $d_0 \ge 0$: $R_{\min} = R_0$.
      * Else if $d_U \le 0$: $R_{\min} = R_U$.
      * Else ($d_0 < 0 < d_U$): $u^* = \text{clamp}\!\left(\frac{R_U - R_0 - U \cdot d_U}{d_0 - d_U},\; 0.0\text{L},\; \text{ld}(U)\right)$, and $R_{\min} = \min(R_0 + d_0 u^*,\; R_U + d_U (u^* - U))$.
    * Safety clamp with midpoint: $R_{\min} = \min(R_{\min}, R_{\text{mid}}) - \epsilon_d$, $R_{\max} = \max(R_{\max}, R_{\text{mid}}) + \epsilon_d$.
  * **If `concavity_sign < 0` ($R$ concave on $[0, U]$):**
    * Symmetric: if $dR_0 < dR_U - 10^{-11}\text{L}$, skip linear bound.
    * $R_{\min} = \min(R_0, R_U)$.
    * Upper tangent intersection: let $d_0 = dR_0 + 10^{-13}\text{L}(1 + |g'(0)|)$ and $d_U = dR_U - 10^{-13}\text{L}(1 + |g'(U)|)$:
      * If $d_0 \le 0$: $R_{\max} = R_0$.
      * Else if $d_U \ge 0$: $R_{\max} = R_U$.
      * Else ($d_0 > 0 > d_U$): $u^* = \text{clamp}\!\left(\frac{R_U - R_0 - U \cdot d_U}{d_0 - d_U},\; 0.0\text{L},\; \text{ld}(U)\right)$, and $R_{\max} = \max(R_0 + d_0 u^*,\; R_U + d_U (u^* - U))$.
    * Safety clamp with midpoint: $R_{\min} = \min(R_{\min}, R_{\text{mid}}) - \epsilon_d$, $R_{\max} = \max(R_{\max}, R_{\text{mid}}) + \epsilon_d$.
  * **Convert to Integer Mantissa Bounds `[c_lo, c_hi]` (Including Floor Shift `>> 4` and $\pm 4$ ULP Platform `libm` Margin):**
    * Because $\hat{L}(u) = \lfloor (|q| \cdot u) / 16 \rfloor$ satisfies $\frac{|q|u}{16} - \frac{15}{16} \le \hat{L}(u) \le \frac{|q|u}{16}$:
      * If $q > 0$: we bound $D(u) = M_y(u) - \hat{L}(u) \in [\lfloor R_{\min} \rfloor - 4,\; \lceil R_{\max} + 1.0\text{L} \rceil + 4]$.
      * If $q < 0$: we bound $D(u) = M_y(u) + \hat{L}(u) \in [\lfloor R_{\min} - 1.0\text{L} \rfloor - 4,\; \lceil R_{\max} \rceil + 4]$.
    * **Profitability Filter:** Compute Haar mantissa span `haar_span = abs_mp((haar_bound.hi.pack() % power(2, f)) - (haar_bound.lo.pack() % power(2, f)))`. Attach the linear bound **only if** `(c_hi - c_lo) * 2 <= haar_span` (at least $2\times$ tighter than Haar).

#### C++ Struct & Overflow-Free CNF Encoding Blueprint
1. In `src/solvers/refinement/dyadic_interval.h`, add to `float_boundt`:
   ```cpp
   struct linear_mantissa_boundt
   {
     bool active = false;
     unsigned u_bits = 0;      // s = f - cell.depth
     mp_integer raw_base = 0;  // cell.key * 2^s
     bool res_sign = false;    // s_y
     mp_integer res_exp = 0;   // E_y in [1, 2^e - 2]
     int q = 0;                // nonzero in ALLOWED_Q, denominator 16
     mp_integer c_lo = 0;
     mp_integer c_hi = 0;
   };
   ```
   and add `linear_mantissa_boundt linear;` + a method `bool excludes_unary_witness(const mp_integer &op0_raw, const ieee_float_valuet &witness) const;` on `float_boundt` that checks `excludes_witness(witness)` first, and if `linear.active`, extracts `u = op0_raw - linear.raw_base`, `w_raw = witness.pack()`, checks witness sign == `res_sign`, witness biased exponent == `res_exp`, computes `l_hat = (abs(q) * u) / 16`, `diff = (q > 0) ? (M_y - l_hat) : (M_y + l_hat)`, and returns `true` if `diff < c_lo || diff > c_hi`.
2. In `src/solvers/refinement/refine_arithmetic.cpp` (inside the 1D `ID_function_application` loop):
   * Call `bound.excludes_unary_witness(a.op0_value, witness_val)` instead of `bound.excludes_witness(witness_val)` so coarse depth $d$ stops zooming immediately when the linear trapezoid excludes the spurious witness!
   * When emitting `rhs` for an `INTERVAL` with `bound.linear.active`:
     * Let `w_calc = spec.f + 8` (31 bits for `float`, 60 bits for `double` — **zero risk of signed overflow** since $|q| \le 64$).
     * `bvt u_bv(a.op0_bv.begin(), a.op0_bv.begin() + bound.linear.u_bits);`
     * `bvt u_ext = bv_utils.zero_extension(u_bv, w_calc);`
     * Decompose `unsigned aq = std::abs(bound.linear.q);` into its 1 or 2 set bit positions `bit_a` (and optional `bit_b`):
       `bvt prod = bv_utils.shift(u_ext, bv_utilst::shiftt::SHIFT_LEFT, bit_a);`
       if second bit set: `prod = bv_utils.add(prod, bv_utils.shift(u_ext, bv_utilst::shiftt::SHIFT_LEFT, bit_b));`
     * `bvt l_hat = bv_utils.shift(prod, bv_utilst::shiftt::SHIFT_LRIGHT, 4);`
     * `bvt my_ext = bv_utils.zero_extension(float_utils.get_fraction(a.result_bv), w_calc);`
     * `bvt diff = (bound.linear.q > 0) ? bv_utils.sub(my_ext, l_hat) : bv_utils.add(my_ext, l_hat);`
     * Conjoin onto `rhs`:
       * `bv_utils.rel(bv_utils.build_constant(bound.linear.c_lo, w_calc), ID_le, diff, bv_utilst::representationt::SIGNED)`
       * `bv_utils.rel(diff, ID_le, bv_utils.build_constant(bound.linear.c_hi, w_calc), bv_utilst::representationt::SIGNED)`
       *(Note: Haar `[bound.lo, bound.hi]` is already conjoined in `rhs`, which automatically enforces `(res_sign, res_exp)` since `bound.lo` and `bound.hi` share `(res_sign, res_exp)`!)*

---

### Task 6.2: Expanded `<math.h>` Coverage (`fabs`, `tan`, `asin`, `acos`, and 2D `atan2`, `hypot`)

1. **Zero-Clause Bitwise Lowering for `fabs` / `fabsf` (`src/goto-programs/lower_dyadic_math.cpp`):**
   * Match `fabs`, `__builtin_fabs`, `fabsf`, `__builtin_fabsf` (1 float/double arg, no user-defined body).
   * Rewrite directly to `abs_exprt(arg)` (cast back to `call_lhs().type()`). CBMC's `boolbv_abs` clears the IEEE-754 sign bit in **0 SAT clauses and 0 refinement iterations**.
2. **Additional 1D Unary Transcendentals (`tan`/`tanf`, `asin`/`asinf`, `acos`/`acosf`):**
   * Add `TAN`, `ASIN`, `ACOS` to `dyadic_math_opt`, `lower_dyadic_math.cpp`, and `parse_dyadic_math_op`.
   * Add `bool may_be_nan = false;` to `float_boundt`:
     * If `may_be_nan && witness.is_NaN()`, `excludes_witness` / `excludes_unary_witness` returns `false`.
     * When emitting CNF for `INTERVAL` with `bound.may_be_nan`, wrap `rhs = prop.lor(float_utils.is_NaN(a.result_bv), rhs);` (and do not attach `linear.active` when `may_be_nan` is true).
   * **`ASIN` / `ACOS` rules:**
     * `NAN_CLASS`, `PLUS_INF`, `MINUS_INF` $\to$ `EXACT_NAN`.
     * `PLUS_ZERO`: `ASIN` $\to +0.0$, `ACOS` $\to \text{round\_nearest}(\pi/2)$; `MINUS_ZERO`: `ASIN` $\to -0.0$, `ACOS` $\to \text{round\_nearest}(\pi/2)$.
     * Finite cell `[x_lo, x_hi]`:
       * If `x_lo > 1.0L || x_hi < -1.0L` $\to$ `EXACT_NAN`.
       * If `x_lo < -1.0L || x_hi > 1.0L` (cell straddles $\pm 1.0$): set `may_be_nan = true`, clamp finite evaluation domain `[cx_lo, cx_hi] = [max(x_lo, -1.0L), min(x_hi, 1.0L)]`.
       * `ASIN` is strictly increasing on `[-1, 1]` (clamp output to `[-\pi/2, +\pi/2]` rounded outward); `ACOS` is strictly decreasing on `[-1, 1]` (clamp output to `[+0.0, \pi]` rounded outward).
   * **`TAN` rules:**
     * `NAN_CLASS`, `PLUS_INF`, `MINUS_INF` $\to$ `EXACT_NAN`; `PLUS_ZERO` $\to +0.0$; `MINUS_ZERO` $\to -0.0$.
     * Finite non-point cell `[x_lo, x_hi]`: let `eps = max(1e-13L, 1e-13L * max(|x_lo|, |x_hi|))`. If `max(|x_lo|, |x_hi|) > trig_ld_limit` or `(x_hi - x_lo) >= pi` or `interval_hits_multiple(x_lo - eps, x_hi + eps, half_pi, pi)`, return `INTERVAL [-Inf, +Inf]` (forces cell split until pole-free). Otherwise `tan` is strictly increasing: evaluate `std::tanl(x_lo)` and `std::tanl(x_hi)` with `pad_ld_outward` (+ Task 6.1 linear bound when in a single normal output octave!). At `is_point` above `trig_ld_limit`, evaluate `std::tan(x)` with 2-ULP outward `nextafter` padding.
3. **2D Binary `<math.h>` Transcendentals (`atan2`/`atan2f` and `hypot`/`hypotf`):**
   * Add `enum class dyadic_binary_math_opt { ATAN2, HYPOT };` and `parse_dyadic_binary_math_op` (`__CPROVER_dyadic_math_atan2`, `atan2f`, `hypot`, `hypotf`).
   * Extend `lower_dyadic_math.cpp` to rewrite bodiless 2-argument `atan2`/`atan2f`/`hypot`/`hypotf` (+ `__builtin_*` variants) into 2-argument `function_application_exprt(sym, {arg0, arg1})` with `mathematical_function_typet({arg_type, arg_type}, arg_type)`.
   * Extend `bv_refinementt::convert_function_application`, `add_approximation` (`a.no_operands = 2`, `op0_bv`, `op1_bv`, `set_frozen`), and `is_witness_covered` / `log_dyadic_statistics`.
   * Implement `float_boundt compute_binary_math_bounds(dyadic_binary_math_opt op, const float_dyadic_cellt &c0, const float_dyadic_cellt &c1)`:
     * In `check_SAT`, refine 2D binary math applications using the existing 2D `make_float_ladder_cell` + greedy per-operand coarsening loop with **`allow_zero = {false, false}`** (so `+0.0`, `-0.0`, `+Inf`, `-Inf`, `NaN` are always isolated into singleton classes) and **no circuit fallback** (since `float_utils` has no `atan2`/`hypot` circuit; refine up to `max_level` where `lo == hi`).
     * **C99 Annex F special cases:**
       * `HYPOT(x, y)`: If either is `PLUS_INF` or `MINUS_INF`, return `EXACT_BITS(+Inf)` **even if the other operand is `NaN`** (IEEE-754 / C99 F.9.4.3!). Else if either is `NaN`, return `EXACT_NAN`. Else on fixed-sign cells, $|x|$ and $|y|$ have fixed sign, so minimum is at $(\min(|c_0.\text{lo}|, |c_0.\text{hi}|), \min(|c_1.\text{lo}|, |c_1.\text{hi}|))$ and maximum is at $(\max, \max)$, evaluated via `std::hypotl` + `pad_ld_outward` (clamped $\ge +0.0$; at 2D point cell use `std::hypot` / `std::hypotl` with 1-ULP safety if `rn_lo != rn_hi`).
       * `ATAN2(y, x)` (`c0 = y`, `c1 = x`): If either is `NaN` $\to$ `EXACT_NAN`. Handle singleton zero/inf combinations per C99 Annex F.9.1.4 (evaluating `std::atan2l(y_ld, x_ld)` on exact signed `±0.0L` / `±InfL` singletons with outward rounding to `[-\pi, +\pi]`, preserving `-0.0` when `y` is `-0.0` and `x > 0` or `x == +0.0`). On `FINITE_NONZERO` $\times$ `FINITE_NONZERO` (or `FINITE_INTERVAL` strictly excluding 0 because `allow_zero = false`!), `(y, x)` lies strictly inside **one open quadrant** (never crossing the negative-$x$ branch cut!), where `atan2(y, x)` is strictly component-wise monotone—evaluate the 4 corners with `std::atan2l` + `pad_ld_outward`.

---

### Task 6.3: Commutative Canonicalization & Structural Congruence Sharing (`UC2` Instant Discharge)

1. In `bv_refinementt` (`src/solvers/refinement/bv_refinement.h`), add a lightweight structural cache:
   ```cpp
   struct approx_cache_keyt
   {
     irep_idt op_tag;
     irep_idt type_id;
     std::size_t width = 0;
     std::vector<unsigned> rm_lits;
     std::vector<std::vector<unsigned>> op_lits;
     bool operator<(const approx_cache_keyt &other) const;
   };
   struct approx_cache_entryt
   {
     bvt result_bv;
     std::size_t approx_id = 0;
   };
   std::map<approx_cache_keyt, approx_cache_entryt> approx_cache;
   ```
2. Inside `add_approximation(const exprt &expr, bvt &bv)` (when `config_.refine_dyadic` is true):
   * Convert the operand `bvt`s (`op0_bv`, `op1_bv`, `op2_bv`, `rm_bv`) **before** pushing a new `approximationt` onto `approximations`! *(Careful: preserve `const std::size_t op_frame = dep_trail.size();` before converting operands so `dep_trail` captures operand dependencies identically!)*
   * Build `approx_cache_keyt`:
     * `op_tag`: for `ID_function_application`, use the math function symbol id (e.g. `__CPROVER_dyadic_math_sinf` / `__CPROVER_dyadic_math_hypotf`); otherwise `expr.id()`.
     * Extract `literalt::get()` vectors for `rm_bv` and each operand `bvt`.
     * **Commutative Canonicalization:** Sort `op_lits[0]` and `op_lits[1]` (swapping them if `op_lits[1] < op_lits[0]`) when `op_tag` is:
       * `ID_mult`
       * `ID_floatbv_plus`
       * `ID_floatbv_mult`
       * `ID_floatbv_fma` *(sort multiply operands `0` and `1` only; keep addend `op_lits[2]` in position 2!)*
       * `__CPROVER_dyadic_math_hypot` or `__CPROVER_dyadic_math_hypotf`
       *(Note: Verified safe in CBMC because `float_utilst` produces a single canonical quiet NaN with no payload asymmetry, and IEEE-754 signed-zero rules for `(+0)+(-0)` vs `(-0)+(+0)` are symmetric in every rounding mode.)*
   * Check `approx_cache.find(cache_key)`:
     * **On cache hit:** set `bv = hit->second.result_bv;`, clean `dep_trail.resize(op_frame);`, push `dep_trail.push_back(hit->second.approx_id);` (so any parent operator records its topological dependency on `cached_approx_id`!), and return `*approx_by_id[hit->second.approx_id]`.
     * **On cache miss:** allocate `approximationt`, store `(a.result_bv, a.id_nr)` in `approx_cache`, and proceed as before.

---

### Task 6.4: Activation-Literal Reclamation of Superseded Cell Clauses

When an operator hits `max_dyadic_splits` and falls back to `emit_full_float_circuit()` / `emit_full_int_circuit()`, all previously added cell comparator clauses stay active in MiniSat BCP unless deactivated.
1. Add `literalt cell_active_lit = const_literal(true);` to `approximationt`.
2. In `add_approximation` (when `config_.refine_dyadic` is true, **before** Solve #1 so `SimpSolver` freezes it up front!):
   ```cpp
   a.cell_active_lit = prop.new_variable();
   prop.set_frozen(a.cell_active_lit);
   a.add_over_assumption(a.cell_active_lit);
   ```
3. Every time a dyadic cell clause is emitted for `a` (1D math, 2D math, float op, or int op), gate it with `a.cell_active_lit`:
   ```cpp
   prop.l_set_to_true(
     prop.limplies(prop.land(a.cell_active_lit, in_cell), rhs));
   ```
4. Inside both `emit_full_float_circuit` and `emit_full_int_circuit` (when `config_.refine_dyadic` is true):
   ```cpp
   a.over_assumptions.clear();
   if(!a.cell_active_lit.is_constant())
     prop.l_set_to_true(!a.cell_active_lit);
   ```
   Asserting `!a.cell_active_lit` permanently satisfies every superseded cell clause in MiniSat immediately upon fallback.

---

### Task 6.5: Proposed Unit Tests, Regression Benchmarks, & Crisp PR Check

#### A. Catch2 Unit Tests (`unit/solvers/refinement/dyadic_refinement.cpp`)
* [x] **6.5.1 Exhaustive Concrete Float Sweep for Task 6.1 Linear Wavelet Bounds:**
  * For each unary op `{SIN, COS, TAN, EXP, LOG, SQRT, ATAN, ASIN, ACOS}`, pick multiple `single_precision()` cells at `mantissa_depth = 8` ($s = 15$, $32{,}768$ concrete `float` bit-patterns per cell!) across positive and negative inputs where `bound.linear.active == true`.
  * Loop over **all $32{,}768$ concrete `float` values** in each cell, compute `float y = std::<op>f(x)`, unpack `y`, and `REQUIRE(!bound.excludes_unary_witness(raw_x, y_val))`! Also verify `bound.linear.active` actually triggers and reduces vertical mantissa width by $> 4\times$ vs Haar. (All $18 \times 32{,}768 = 589{,}824$ checks passed.)
* [x] **6.5.2 Domain-Straddle & Asymptote Soundness (`asin`, `acos`, `tan`, `atan2`, `hypot`):**
  * Test `asinf` / `acosf` cells straddling `+1.0f` and `-1.0f` (`may_be_nan == true`, accepting both `NaN` and `±pi/2` / `0`), `tanf` straddling `pi/2` (`[-Inf, +Inf]`), `hypotf(+Inf, NaN) == +Inf`, and `atan2f` across all 4 quadrants + `(±0.0f, -1.0f)` branch cut (`±pi`).
* [x] **6.5.3 Congruence Cache & Activation-Literal Reclamation (`satcheckt` with Simplifier ON):**
  * Verify `x + y == y + x` and `fmaf(a, b, c) == fmaf(b, a, c)` share a single `approximationt` node (`total_cells == 0`, `circuit_fallback == 0`).
  * Force an integer/float operator past `--max-dyadic-splits 2` into fallback and verify `SAT`/`UNSAT` soundness after `!cell_active_lit` reclamation.

#### B. CBMC Regression & Paper Benchmarks (`regression/cbmc/dyadic_refinement/`)
* [x] **6.5.4 `math_pythagorean_linear.c` / `.desc`:**
  * Prove `sinf(x)*sinf(x) + cosf(x)*cosf(x) >= 0.95f && <= 1.05f` for `x in [-3.14159f, 3.14159f]` under `--refine-dyadic` (previously **timed out >25s** with 0th-order Haar; measured: **`VERIFICATION SUCCESSFUL` in `14.44s`**, 208 iterations, 447 cells).
* [x] **6.5.5 `math_expf_linear.c` / `.desc`:**
  * Prove `expf(x) >= 1.0f + x - 1e-4f && expf(x) <= 2.72f` for `x in [0.0f, 1.0f]` (with adaptive `shift_r` linear wavelet right-shift: **`VERIFICATION SUCCESSFUL` in `0.20s`**, 47 iterations, 72 cells, down from `2.05s` / 421 cells with fixed `shift_r=4`).
* [x] **6.5.6 `math_aerospace_kinematics.c` & `math_aerospace_bug_sat.c`:**
  * Coordinated-turn & wind-triangle flight-control laws exercising `tanf(roll)`, `atan2f(vy, vx)`, `hypotf(vn, ve)`, `asinf(climb_ratio)`, and `fabsf(err)` (`VERIFICATION SUCCESSFUL` in `1.72s`, `VERIFICATION FAILED` in `1.70s`).
* [x] **6.5.7 Re-verify `float_add_commutativity.c` (UC2):**
  * Confirmed `float_add_commutativity.desc` passes in **`0.04s`** with `total_cells=0`, `circuit_fallback=0`, and `Total iterations: 1` (down from `10.01s` default / `10.02s` `--refine-arithmetic`).

#### C. Final PR Hygiene & Benchmark Table Update
* [x] **6.5.8 Formatting & Guardrail Check:**
  * Ran `clang-format -i` on all modified C++ files in `src/solvers/refinement/`, `src/goto-programs/lower_dyadic_math.*`, `src/goto-checker/solver_factory.cpp`, and `unit/solvers/refinement/dyadic_refinement.cpp`.
  * Verified `git status -sb` shows **zero** changes to `float_bv.*`, `float_utils.*`, `math.c`, `AGENTS.md`, or `.gitignore`.
  * Ran `./build/bin/unit "[dyadic]"` (**15/15 test cases / 15,015,667 assertions passed**) and `regression/cbmc/dyadic_refinement` (**29/29 tests passed**).

### Post-Phase-6 Verified Benchmark Results (Haar $M=1$ vs. Linear Wavelets $M=2$ & Congruence Sharing)

| Benchmark | `default` | `--refine-arithmetic` | Phase 5 (`M=1` Haar) | Phase 6 (`M=2` Linear / Congruence) | Dyadic Telemetry |
|---|---|---|---|---|---|
| `math_expf_linear.c` (`expf(x) >= 1+x-1e-4`) | FAIL (0.24s, coarse stub) | FAIL (0.26s, coarse stub) | 2.05s / 421c (fixed `shift_r=4`) | **SUCCESS (0.20s, 47 it)** | `math=1, cells=72, pure_dyadic=1` |
| `math_pythagorean_linear.c` (`sin^2+cos^2` on $[-\pi,\pi]$) | FAIL (0.25s, coarse stub) | FAIL (0.12s, coarse stub) | TIMEOUT (>25s) | **SUCCESS (14.44s, 208 it)** | `float=3, math=2, cells=447, pure_dyadic=2` |
| `math_identities.c` | FAIL (0.30s, coarse stub) | FAIL (0.20s, coarse stub) | SUCCESS (3.06s, 126 it, 553c) | **SUCCESS (1.23s, 63 it)** | `float=5, math=3, cells=232, pure_dyadic=3` (**2.5× faster, 2.4× fewer cells**) |
| `math_sin_cos.c` | FAIL (0.17s, coarse stub) | FAIL (0.15s, coarse stub) | SUCCESS (0.19s, 52 it, 159c) | **SUCCESS (0.23s, 72 it)** | `math=4, cells=171, pure_dyadic=4` |
| `math_exp_log.c` | FAIL (0.54s, coarse stub) | FAIL (0.76s, coarse stub) | SUCCESS (0.10s, 26 it, 60c) | **SUCCESS (0.11s, 28 it)** | `math=3, cells=61, pure_dyadic=3` |
| `math_aerospace_kinematics.c` (`tanf/atan2f/hypotf/asinf/fabsf`) | FAIL (0.12s, coarse stub) | FAIL (0.12s, coarse stub) | Unsupported | **SUCCESS (1.72s, 152 it)** | `float=1, math=4, cells=382, pure_dyadic=4` |
| `math_aerospace_bug_sat.c` (`tanf/atan2f/hypotf/asinf/fabsf`) | FAIL (0.11s, coarse stub) | FAIL (0.11s, coarse stub) | Unsupported | **FAIL (1.70s, 160 it)** | `float=1, math=4, cells=400, pure_dyadic=4` |
| `float_add_commutativity.c` (`UC2`) | SUCCESS (10.01s) | SUCCESS (10.02s) | - | **SUCCESS (0.04s, 1 it)** | `float=1, cells=0, fallback=0` (**250× faster**) |

---

## 9. Production Handoff Follow-Up (`a682298e0c` Field Findings & Fixes)

Following field testing on Ubuntu 24.04 (`GCC 13.3.0`, `glibc 2.39`) and production proof harnesses (captured in synthetic reproducers `uc6_*`, `uc7_*`, and `split_*`), the following fixes and tests were added:

1. **Portable C++17 `std::` Math Overloads (`GCC 13` / `libstdc++` Compatibility):**
   * Replaced all C99-suffixed `std::<fn>l` and `std::<fn>f` calls in `src/solvers/refinement/dyadic_interval.cpp` and `unit/solvers/refinement/dyadic_refinement.cpp` with standard unsuffixed `std::<fn>(...)` overloads on `long double` / `float` arguments, fixing compilation on `libstdc++` < GCC 14 without touching `<math.h>` global-namespace workarounds.
2. **Host-Independent Unit Test Oracle & Correctly Rounded `libm` Assumption:**
   * On `glibc 2.39`, `tanf(1.5707964f)` (`0x3fc90fdb`) is 1 ULP off (`-22877334.0f`) from the correctly rounded IEEE-754 value (`-22877332.0f`). Updated `eval_f32` in `unit/solvers/refinement/dyadic_refinement.cpp` to compute transcendental reference values via `static_cast<float>(std::<fn>(static_cast<long double>(x)))`, keeping `0x3fc90fdb` explicitly covered.
   * **Modelling note:** Dyadic `<math.h>` point-cell bounds assume a correctly rounded `libm`.
3. **SAT Backend Support (`CaDiCaL`):**
   * `--refine-dyadic` supports both MiniSat2 (default) and CaDiCaL when configured with `-Dsat_impl="minisat2;cadical"`. Note that CBMC's CMake default `sat_impl=minisat2` silently falls back to MiniSat if CaDiCaL was not compiled in.
4. **Adaptive Fine-Split Fallback Cap (`bv_refinement.h`, `refine_arithmetic.cpp`):**
   * Previously, `compute_effective_max_splits()` capped total `a.dyadic_splits` (e.g., 16 for 32-bit float add/sub, 24 for mul/div), causing shared multiply/divide chains like `split_mul_16` to fall back prematurely after 24 cheap coarse (`level <= 1`) splits.
   * Replaced total-split gating with `a.fine_splits` (incremented only when `max_nonconst_lvl >= 2` under `use_ladder`, or `max_nonconst_d >= exp_end` otherwise; capped at `12`/`16` for 32-bit float add-sub/mul-div and `24`/`48` for 64-bit), while still enforcing explicit `--max-dyadic-splits` caps against `a.dyadic_splits`.
5. **Verified Handoff Regression Benchmarks (`regression/cbmc/dyadic_refinement/` — 36/36 Passed):**

| Benchmark | Pre-Fix (`a682298e0c` implicit cap) | Post-Fix (`fine_splits` cap) | Dyadic Telemetry |
|---|---|---|---|
| `split_mul_16` (`16`-stage `*` chain) | 14.31s (320 it, `fb=13/16`) | **5.53s** (386 it, `fb=0/16`) | `float=16, cells=440, pure_dyadic=16` (**2.6× faster, 0 fallbacks**) |
| `split_div_4` (`4`-stage `-`/`/` chain) | ~2.5s (`fb=13/16`) | **2.51s** (194 it, `fb=0/16`) | `float=16, cells=394, pure_dyadic=16` (**0 fallbacks**) |
| `split_div_8` (`8`-stage `-`/`/` chain) | 8.86s (`fb=19/32`) | **18.37s** (530 it, `fb=0/32`) | `float=32, cells=941, pure_dyadic=32` (matches `0cdbcd4896` 18.5s; faster than fork eager 22.5s) |
| `uc6_count_period_round` (`5`-lane saturating cast) | 4.98s (`fb=15`) | **5.30s** (71 it, `fb=15`) | `float=15, cells=449, pure_dyadic=0` (stock/fork/`0cdbcd4896` timeout 120s) |
| `uc7_copied_product` (congruence sharing) | **0.04s** (1 it, `fb=0`) | **0.04s** (1 it, `fb=0`) | `float=5, cells=0, pure_dyadic=5` (stock/fork/`--refine-arithmetic`/`0cdbcd4896` timeout 120s) |

6. **Future Work:**
   * On multi-failing-property harnesses (where CaDiCaL field testing saw ~3.2× slowdown across 26 failing properties), adding cheap concrete candidate-model replay before refinement and/or a non-silent warning when `--sat-solver cadical` is unavailable remain clean future improvements.

---

## 10. IEEE-754 `libm` ULP Tolerance & Paper Ablation Controls

1. **IEEE-754 Exact `sqrt` vs. Target-`libm` Transcendental ULP Tolerance (`--dyadic-libm-ulp <n>`, default `2`):**
   * `sqrt`/`sqrtf` remain exact (`eff_ulp = 0`, `EXACT_BITS` on singleton cells) per IEEE-754 §5.4.1 regardless of `--dyadic-libm-ulp`.
   * Non-`sqrt` `<math.h>` transcendentals (`sin`, `cos`, `tan`, `exp`, `log`, `atan`, `asin`, `acos`, `atan2`, `hypot` in `float`/`double`) widen non-identity outputs by `±libm_ulp` ULPs before mathematical range clamps (covering 1–2 ULP `glibc`/`newlib` deviations such as `glibc 2.39` `tanf(0x3fc90fdb) == -22877334.0f` vs. CR-libm `-22877332.0f`), with linear envelope error margins scaled by `max(4, eff_ulp + 2)` ULPs. Passing `--dyadic-libm-ulp 0` restores strict `CR-libm` (0.5-ULP) behavior.
   * `step_float_ulps` preserves sign across `±0.0` so subnormal values near `x = 0` cannot step across `0.0` into opposite-sign subnormals, and C99 exact identities (`log(1) = +0`, `acos(1) = +0`, `hypot(0,0) = +0`, `atan2(±0,+x) = ±0`, etc.) remain `EXACT_BITS`.

2. **Ablation CLI Options & Congruence Telemetry (`--no-dyadic-congruence`, `--no-dyadic-linear`):**
   * `--no-dyadic-congruence` disables `approx_cache` structural/commutative congruence sharing and operand canonicalization so EUF congruence contributions can be isolated from MRA wavelet refinement.
   * `--no-dyadic-linear` disables 1st-order shift-and-add linear ($M=2$) wavelet envelopes, isolating 0th-order Haar ($M=1$) performance from the same binary.
   * `log_dyadic_statistics()` now appends `congruence_hits=<count>` to the `Dyadic MRA ops:` line.

3. **Verified Ablation & Unit Verification Results (16/16 Catch2 tests / 15,015,689 assertions; 36/36 `dyadic_refinement` regressions):**

| Benchmark | Default (`--refine-dyadic`) | Ablation Variant | Result / Impact |
|---|---|---|---|
| `float_add_commutativity.c` (`UC2`) | **0.05s** (1 it, `cells=0`, `congruence_hits=1`) | `--no-dyadic-congruence`: **9.81s** (21 it, `cells=50`, `fb=2`, `congruence_hits=0`) | Isolates congruence sharing (**196×** wall-clock speedup) |
| `uc7_copied_product.c` | **0.05s** (1 it, `cells=0`, `congruence_hits=2`) | `--no-dyadic-congruence`: **TIMEOUT (>15s)** | Isolates structural sharing on duplicated DAGs |
| `math_expf_linear.c` | **0.19s** (50 it, `cells=67`) | `--no-dyadic-linear`: **2.11s** (443 it, `cells=460`) | Isolates $M=2$ linear wavelets (**11.1×** faster, **6.9×** fewer cells) |
| `math_identities.c` | **0.99s** (64 it, `cells=221`) | `--no-dyadic-linear`: **1.43s** (91 it, `cells=304`) | Isolates $M=2$ linear wavelets (**1.44×** faster, **1.38×** fewer cells) |
| `math_aerospace_kinematics.c` | **1.96s** (159 it, `cells=451`, `ulp=2`) | `--dyadic-libm-ulp 0`: **2.02s** (149 it, `cells=449`) | `libm` ULP soundness adds negligible solver overhead |
