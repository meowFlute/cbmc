/*******************************************************************\

Module: Exhaustive symmetry check of the binary16 multiplier circuit

\*******************************************************************/

/// \file
/// Checks that the CNF that float_utilst::mul produces for binary16 (the
/// entry point boolbvt::convert_floatbv_op uses for floatbv_mult) gives the
/// same outputs for mul(x, y) and mul(y, x), for all 2^32 operand pairs.
///
/// The CNF is recorded through cnf_clause_listt, i.e. with the cnft gate
/// encodings and constant folding that satcheckt receives. It is not purely
/// functional: bv_utilst's compact comparison (COMPACT_LT_OR_LE) introduces
/// existential "compare below" variables. So it is evaluated by unit
/// propagation (UP) from the 32 input bits, bit-parallel on 256 pairs:
///  1. every literal UP derives holds in every model of the CNF;
///  2. every output must be derived (so the outputs are unique), no variable
///     may be derived both ways, and
///  3. assigning 'false' to the variables UP left open must satisfy every
///     clause (so a model exists: the CNF constrains no input).
/// Then the CNF is exactly a function of the inputs, which is compared.
/// UP runs along a static schedule of (clause, implied literal) steps learnt
/// on sample inputs; a block where it does not reach 2 and 3 is redone with
/// UP to the fixpoint over all clauses. The schedule only affects speed.

#include <util/ieee_float.h>
#include <util/invariant.h>

#include <solvers/floatbv/float_utils.h>
#include <solvers/sat/cnf_clause_list.h>

#include <testing-utils/message.h>
#include <testing-utils/use_catch.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <random>
#include <set>
#include <vector>

namespace
{
constexpr std::size_t W = 4;          // 64-bit words per block
constexpr std::size_t LANES = 64 * W; // input pairs per block
static_assert(LANES == 256, "block b holds x = b >> 8, y >> 8 = b & 0xFF");
constexpr std::uint64_t ALL = ~std::uint64_t{0};
typedef std::uint32_t u32;

#if defined(__GNUC__) && !defined(__clang__) && defined(__x86_64__)
#  define FMUL_SIMD __attribute__((target_clones("avx2", "default")))
#else
#  define FMUL_SIMD
#endif

/// cnft as satcheckt sees it; also counts the constraint entry points,
/// which a purely functional circuit must not use.
class recording_cnft : public cnf_clause_listt
{
public:
  explicit recording_cnft(message_handlert &mh) : cnf_clause_listt(mh)
  {
  }
  void l_set_to(literalt a, bool value) override
  {
    ++set_to_calls;
    cnf_clause_listt::l_set_to(a, value);
  }
  void set_equal(literalt a, literalt b) override
  {
    ++set_equal_calls;
    cnf_clause_listt::set_equal(a, b);
  }
  void set_assignment(literalt, bool) override
  {
    UNREACHABLE;
  }
  bool is_in_conflict(literalt) const override
  {
    UNREACHABLE;
  }
  std::size_t set_to_calls = 0, set_equal_calls = 0;
};

/// literal encoding: 2 * var + sign; the value masks of literal e are at
/// tf[e * W] ("e is true"), so tf[(2v) * W] = v true, tf[(2v+1) * W] = v false
u32 enc(literalt l)
{
  return l.var_no() * 2 + (l.sign() ? 1 : 0);
}

struct netlistt
{
  std::size_t no_vars = 0;
  std::vector<u32> clause_begin; // into lits; one extra entry at the end
  std::vector<u32> lits;
  std::vector<u32> clause_of; // per position in lits
  std::vector<bool> fixed;    // inputs and the constant variable 0
  std::vector<u32> inputs;    // x0..x15, y0..y15 (variables)
  std::vector<u32> outputs;   // a0..a15, b0..b15 (encoded literals)
  struct stept
  {
    u32 head, others_begin, others_end;
    bool assign; // first step implying this literal
  };
  std::vector<stept> schedule;
  std::vector<u32> others; // negations of the other literals of each step
  /// clauses the schedule does not cover, which check() evaluates
  std::vector<u32> check_clauses;
  /// variables that must be derived in every lane (when no fallback)
  std::vector<u32> must_derive;
  /// the second circuit is the first with x and y swapped, clause by clause
  bool swap_isomorphic = false;
  std::size_t late_steps = 0;
  /// literals read before their first write: reset to 0 for each block
  std::vector<u32> read_first;
  std::size_t input_constraints = 0, unused_vars = 0;
  std::size_t set_to_calls = 0, set_equal_calls = 0;
  std::size_t vars_a = 0, clauses_a = 0, vars_b = 0, clauses_b = 0;
};

/// Builds mul(x, y) and either mul(y, x) or, if \p planted, the
/// non-symmetric mul(x, y') with bit 0 of y flipped.
netlistt build(ieee_floatt::rounding_modet rm, bool planted)
{
  recording_cnft prop(null_message_handler);
  const bvt x = prop.new_variables(16);
  const bvt y = prop.new_variables(16);
  float_utilst float_utils(prop);
  float_utils.spec = ieee_float_spect::half_precision();
  bvt rm_bv; // the constant rounding mode as boolbvt converts it
  for(std::size_t i = 0; i < 32; i++)
    rm_bv.push_back(const_literal(((unsigned)rm >> i) & 1));
  float_utils.set_rounding_mode(rm_bv);

  netlistt n;
  const std::size_t v0 = prop.no_variables(), c0 = prop.no_clauses();
  const bvt a = float_utils.mul(x, y);
  const std::size_t v1 = prop.no_variables(), c1 = prop.no_clauses();
  bvt y2 = y;
  if(planted)
    y2[0] = !y2[0];
  const bvt b = planted ? float_utils.mul(x, y2) : float_utils.mul(y, x);
  n.vars_a = v1 - v0;
  n.clauses_a = c1 - c0;
  n.vars_b = prop.no_variables() - v1;
  n.clauses_b = prop.no_clauses() - c1;
  n.set_to_calls = prop.set_to_calls;
  n.set_equal_calls = prop.set_equal_calls;
  REQUIRE(a.size() == 16);
  REQUIRE(b.size() == 16);

  n.no_vars = prop.no_variables();
  n.fixed.assign(n.no_vars, false);
  n.fixed[0] = true;
  std::vector<bool> used(n.no_vars, false);
  for(const bvt *in : {&x, &y})
    for(const auto &l : *in)
    {
      n.inputs.push_back(l.var_no());
      n.fixed[l.var_no()] = true;
    }
  for(const bvt *out : {&a, &b})
    for(const auto &l : *out)
    {
      n.outputs.push_back(enc(l));
      used[l.var_no()] = true;
    }
  for(const auto &clause : prop.get_clauses())
  {
    bool only_fixed = true;
    n.clause_begin.push_back(n.lits.size());
    for(const auto &l : clause)
    {
      n.clause_of.push_back(n.clause_begin.size() - 1);
      n.lits.push_back(enc(l));
      used[l.var_no()] = true;
      only_fixed = only_fixed && n.fixed[l.var_no()];
    }
    if(only_fixed)
      ++n.input_constraints;
  }
  n.clause_begin.push_back(n.lits.size());
  for(std::size_t v = 1; v < n.no_vars; v++)
    if(!used[v] && !n.fixed[v])
      ++n.unused_vars;

  // is the second circuit the first one with x and y swapped?
  auto map = [&](u32 e)
  {
    const u32 v = e >> 1;
    for(std::size_t i = 0; i < 16; i++)
      if(v == x[i].var_no() || v == y[i].var_no())
        return (u32)enc(v == x[i].var_no() ? y[i] : x[i]) ^ (e & 1);
    return v >= v0 && v < v1 ? e + 2 * (u32)(v1 - v0) : e;
  };
  n.swap_isomorphic =
    !planted && n.clauses_a == n.clauses_b && n.vars_a == n.vars_b;
  for(std::size_t c = c0; n.swap_isomorphic && c < c1; c++)
  {
    const u32 ca = n.clause_begin[c], cb = n.clause_begin[c - c0 + c1];
    n.swap_isomorphic =
      n.clause_begin[c + 1] - ca == n.clause_begin[c - c0 + c1 + 1] - cb;
    // cnft sorts the literals of a clause, so compare them as sets
    std::vector<u32> la, lb;
    for(u32 i = 0; n.swap_isomorphic && ca + i < n.clause_begin[c + 1]; i++)
    {
      la.push_back(map(n.lits[ca + i]));
      lb.push_back(n.lits[cb + i]);
    }
    std::sort(la.begin(), la.end());
    std::sort(lb.begin(), lb.end());
    n.swap_isomorphic = n.swap_isomorphic && la == lb;
  }
  for(std::size_t i = 0; n.swap_isomorphic && i < 16; i++)
    n.swap_isomorphic = map(n.outputs[i]) == n.outputs[16 + i];
  return n;
}

struct simulatort
{
  const netlistt &n;
  std::vector<std::uint64_t> tf; // 2 * no_vars * W
  std::vector<std::uint64_t> saved;
  std::uint64_t bad[W], diff[W];
  std::size_t fallbacks = 0;

  explicit simulatort(const netlistt &_n) : n(_n), tf(2 * _n.no_vars * W, 0)
  {
    for(std::size_t w = 0; w < W; w++)
      tf[1 * W + w] = ALL; // variable 0 is 'false'
  }

  /// input bit k (0..15: y, 16..31: x) of all lanes
  void set_input(std::size_t k, const std::uint64_t *bits)
  {
    const std::size_t v = n.inputs[k < 16 ? 16 + k : k - 16];
    for(std::size_t w = 0; w < W; w++)
    {
      tf[2 * v * W + w] = bits[w];
      tf[(2 * v + 1) * W + w] = ~bits[w];
    }
  }

  /// lanes of block \p b: pair p = b * LANES + lane, x = p >> 16,
  /// y = p & 0xffff
  void set_block(u32 b)
  {
    static const std::uint64_t pattern[6] = {
      0xAAAAAAAAAAAAAAAAull,
      0xCCCCCCCCCCCCCCCCull,
      0xF0F0F0F0F0F0F0F0ull,
      0xFF00FF00FF00FF00ull,
      0xFFFF0000FFFF0000ull,
      0xFFFFFFFF00000000ull};
    for(std::size_t k = 0; k < 32; k++)
    {
      std::uint64_t bits[W];
      for(std::size_t w = 0; w < W; w++)
      {
        const std::uint64_t base = (std::uint64_t)b * LANES + w * 64;
        bits[w] = k < 6 ? pattern[k] : (((base >> k) & 1) ? ALL : 0);
      }
      set_input(k, bits);
    }
  }

  void set_pairs(const std::vector<u32> &xs, const std::vector<u32> &ys)
  {
    for(std::size_t k = 0; k < 32; k++)
    {
      std::uint64_t bits[W] = {};
      for(std::size_t i = 0; i < LANES; i++)
      {
        const u32 p = (xs[i] << 16) | ys[i];
        bits[i / 64] |= (std::uint64_t)((p >> k) & 1) << (i % 64);
      }
      set_input(k, bits);
    }
  }

  void clear()
  {
    for(std::size_t v = 0; v < n.no_vars; v++)
      if(!n.fixed[v])
        std::fill(tf.begin() + 2 * v * W, tf.begin() + 2 * (v + 1) * W, 0);
  }

  FMUL_SIMD void run_schedule()
  {
    std::uint64_t *const t = tf.data();
    for(const u32 l : n.read_first)
      for(std::size_t w = 0; w < W; w++)
        t[l * W + w] = 0;
    const u32 *const others = n.others.data();
    for(const auto &s : n.schedule)
    {
      std::uint64_t r[W];
      for(std::size_t w = 0; w < W; w++)
        r[w] = ALL;
      for(u32 i = s.others_begin; i < s.others_end; i++)
      {
        const std::uint64_t *src = t + others[i] * W;
        for(std::size_t w = 0; w < W; w++)
          r[w] &= src[w];
      }
      std::uint64_t *dst = t + s.head * W;
      if(s.assign)
        for(std::size_t w = 0; w < W; w++)
          dst[w] = r[w];
      else
        for(std::size_t w = 0; w < W; w++)
          dst[w] |= r[w];
    }
  }

  /// UP to the fixpoint over every (clause, literal) step; records in
  /// \p events (sweep, step) whenever a step derives a new literal
  void run_fixpoint(std::set<std::uint64_t> *events)
  {
    std::uint64_t *const t = tf.data();
    for(std::uint64_t sweep = 0, changed = 1; changed; sweep++)
    {
      changed = 0;
      for(u32 c = 0; c + 1 < n.clause_begin.size(); c++)
        for(u32 h = n.clause_begin[c]; h < n.clause_begin[c + 1]; h++)
        {
          if(n.fixed[n.lits[h] >> 1])
            continue;
          std::uint64_t r[W], fresh = 0;
          for(std::size_t w = 0; w < W; w++)
            r[w] = ALL;
          for(u32 i = n.clause_begin[c]; i < n.clause_begin[c + 1]; i++)
            if(i != h)
              for(std::size_t w = 0; w < W; w++)
                r[w] &= t[(n.lits[i] ^ 1) * W + w];
          for(std::size_t w = 0; w < W; w++)
          {
            fresh |= r[w] & ~t[n.lits[h] * W + w];
            t[n.lits[h] * W + w] |= r[w];
          }
          if(fresh)
          {
            changed = 1;
            if(events)
              events->insert((sweep << 32) | h);
          }
        }
    }
  }

  /// conditions 2 and 3 of the file comment; sets bad and diff. Unless
  /// \p full, only the clauses the schedule does not cover are evaluated
  /// (see learn_schedule), and must_derive is checked instead.
  FMUL_SIMD void check(bool full)
  {
    const std::uint64_t *const t = tf.data();
    std::uint64_t b[W] = {};
    for(std::size_t v = 1; v < n.no_vars; v++)
      for(std::size_t w = 0; w < W; w++)
        b[w] |= t[2 * v * W + w] & t[(2 * v + 1) * W + w];
    if(!full)
      for(const u32 v : n.must_derive)
        for(std::size_t w = 0; w < W; w++)
          b[w] |= ~(t[2 * v * W + w] | t[(2 * v + 1) * W + w]);
    const std::size_t no_clauses =
      full ? n.clause_begin.size() - 1 : n.check_clauses.size();
    for(std::size_t k = 0; k < no_clauses; k++)
    {
      const u32 c = full ? k : n.check_clauses[k];
      std::uint64_t sat[W] = {};
      for(u32 i = n.clause_begin[c]; i < n.clause_begin[c + 1]; i++)
      {
        const u32 l = n.lits[i];
        const std::uint64_t m = 0 - (std::uint64_t)(l & 1);
        for(std::size_t w = 0; w < W; w++)
          sat[w] |= t[(l & ~1u) * W + w] ^ m; // open variables are false
      }
      for(std::size_t w = 0; w < W; w++)
        b[w] |= ~sat[w];
    }
    for(std::size_t w = 0; w < W; w++)
      diff[w] = 0;
    for(std::size_t i = 0; i < 16; i++)
    {
      const u32 oa = n.outputs[i], ob = n.outputs[16 + i];
      for(std::size_t w = 0; w < W; w++)
      {
        b[w] |= ~(t[oa * W + w] | t[(oa ^ 1) * W + w]);
        b[w] |= ~(t[ob * W + w] | t[(ob ^ 1) * W + w]);
        diff[w] |= t[oa * W + w] ^ t[ob * W + w];
      }
    }
    for(std::size_t w = 0; w < W; w++)
      bad[w] = b[w];
  }

  bool any_bad() const
  {
    std::uint64_t b = 0;
    for(std::size_t w = 0; w < W; w++)
      b |= bad[w];
    return b != 0;
  }

  /// evaluate the current inputs; afterwards bad, diff and output() are set
  void eval()
  {
    run_schedule();
    check(false);
    if(any_bad())
    {
      ++fallbacks;
      clear();
      run_fixpoint(nullptr);
      check(true);
      saved = tf;
      clear(); // run_schedule relies on unscheduled literals being 0
    }
    else
      saved.clear();
  }

  /// output of circuit \p which (0: a, 1: b) in \p lane
  unsigned output(unsigned which, std::size_t lane) const
  {
    const auto &t = saved.empty() ? tf : saved;
    unsigned result = 0;
    for(std::size_t i = 0; i < 16; i++)
    {
      const u32 l = n.outputs[which * 16 + i];
      result |= (unsigned)((t[l * W + lane / 64] >> (lane % 64)) & 1) << i;
    }
    return result;
  }
};

constexpr std::uint64_t LATE_MARGIN = 2;

/// Learn the UP schedule from UP to the fixpoint on sample inputs, so that
/// one pass over it replays the fixpoint computation; inputs needing more
/// are handled by the fallback. Also determines which clauses check() must
/// evaluate and which variables must always be derived.
void learn_schedule(netlistt &n)
{
  std::set<std::uint64_t> events;
  std::vector<bool> open_seen(n.no_vars, false);
  simulatort sim(n);
  std::mt19937 gen(42);
  std::uniform_int_distribution<u32> dist(0, 0xFFFF);
  const u32 special_exp[] = {0, 1, 2, 14, 15, 16, 29, 30, 31};
  auto pick = [&](bool special)
  {
    u32 v = dist(gen);
    if(special)
      v = (v & 0x83FF) | (special_exp[dist(gen) % 9] << 10);
    if(special && dist(gen) % 4 == 0)
      v &= 0xFC00 | (dist(gen) & 3); // tiny fractions
    return v;
  };
  std::vector<u32> xs(LANES), ys(LANES);
  for(std::size_t i = 0; i < 256; i++)
  {
    if(i % 4 == 3)
      sim.set_block(dist(gen) << 8 | dist(gen) >> 8);
    else
    {
      for(std::size_t j = 0; j < LANES; j++)
      {
        xs[j] = pick(i % 2);
        ys[j] = pick(i % 2);
      }
      sim.set_pairs(xs, ys);
    }
    sim.clear();
    sim.run_fixpoint(&events);
    for(std::size_t v = 1; v < n.no_vars; v++)
      for(std::size_t w = 0; w < W; w++)
        if(~(sim.tf[2 * v * W + w] | sim.tf[(2 * v + 1) * W + w]))
          open_seen[v] = true;
  }

  // First the steps that fired in the first sweep, plus the step of every
  // clause towards its largest variable (the defining direction of a
  // Tseitin gate), fired or not, in clause order.
  std::set<u32> first, late;
  for(const std::uint64_t e : events)
  {
    if(e >> 32 == 0)
      first.insert((u32)e);
    else
      late.insert((u32)e);
  }
  for(u32 c = 0; c + 1 < n.clause_begin.size(); c++)
  {
    u32 h = n.clause_begin[c];
    for(u32 i = h; i < n.clause_begin[c + 1]; i++)
      if(n.lits[i] >> 1 > n.lits[h] >> 1)
        h = i;
    if(!n.fixed[n.lits[h] >> 1])
      first.insert(h);
  }
  std::vector<u32> sequence(first.begin(), first.end());
  // Then, repeated, the steps that fired in a later sweep, every step of a
  // clause with an existential (ever open) variable, and the first-sweep
  // steps in the cone of influence of those variables.
  std::vector<bool> cone(n.no_vars, false);
  for(u32 c = 0; c + 1 < n.clause_begin.size(); c++)
  {
    bool existential = false;
    for(u32 i = n.clause_begin[c]; i < n.clause_begin[c + 1]; i++)
      existential = existential || open_seen[n.lits[i] >> 1];
    for(u32 i = n.clause_begin[c]; existential && i < n.clause_begin[c + 1];
        i++)
      if(!n.fixed[n.lits[i] >> 1])
      {
        late.insert(i);
        cone[n.lits[i] >> 1] = true;
      }
  }
  for(const u32 h : sequence)
  {
    const u32 c = n.clause_of[h];
    for(u32 i = n.clause_begin[c]; i < n.clause_begin[c + 1]; i++)
      if(i != h && cone[n.lits[i] >> 1])
      {
        late.insert(h);
        cone[n.lits[h] >> 1] = true;
      }
  }
  const std::uint64_t sweeps = events.empty() ? 0 : *events.rbegin() >> 32;
  n.late_steps = late.size();
  for(std::uint64_t i = 0; i < sweeps + LATE_MARGIN; i++)
    sequence.insert(sequence.end(), late.begin(), late.end());

  // a literal read before its first write in the schedule must start each
  // block as 0 (not derived), and that write must not overwrite
  std::vector<bool> assigned(2 * n.no_vars, false);
  for(const u32 h : sequence)
  {
    const u32 c = n.clause_of[h];
    for(u32 i = n.clause_begin[c]; i < n.clause_begin[c + 1]; i++)
      if(i != h && !n.fixed[n.lits[i] >> 1] && !assigned[n.lits[i] ^ 1])
      {
        assigned[n.lits[i] ^ 1] = true;
        n.read_first.push_back(n.lits[i] ^ 1);
      }
    netlistt::stept s{n.lits[h], (u32)n.others.size(), 0, !assigned[n.lits[h]]};
    assigned[n.lits[h]] = true;
    for(u32 i = n.clause_begin[c]; i < n.clause_begin[c + 1]; i++)
      if(i != h)
        n.others.push_back(n.lits[i] ^ 1);
    s.others_end = n.others.size();
    n.schedule.push_back(s);
  }

  // A clause C is covered if some step (C, l0) at position p reads only
  // literals that no later step writes, and no variable of C was ever left
  // open. Suppose the completion (open variables false) violated C in a
  // lane where no variable of C is open: every other literal is derived
  // false, which the step saw (no later writes), so it derived l0, and l0
  // is false only if its variable is derived both ways: a conflict. So
  // checking conflicts and must_derive (all variables never seen open)
  // implies that covered clauses hold.
  std::vector<u32> last_write(2 * n.no_vars, 0);
  std::vector<bool> written(2 * n.no_vars, false);
  for(u32 p = 0; p < n.schedule.size(); p++)
  {
    last_write[n.schedule[p].head] = p;
    written[n.schedule[p].head] = true;
  }
  std::vector<bool> covered(n.clause_begin.size() - 1, false);
  u32 p = 0;
  for(const u32 h : sequence)
  {
    const u32 c = n.clause_of[h];
    const netlistt::stept &s = n.schedule[p];
    bool ok = true;
    for(u32 i = s.others_begin; ok && i < s.others_end; i++)
      ok = !written[n.others[i]] || last_write[n.others[i]] < p;
    for(u32 i = n.clause_begin[c]; ok && i < n.clause_begin[c + 1]; i++)
      ok = !open_seen[n.lits[i] >> 1];
    if(ok)
      covered[c] = true;
    ++p;
  }
  for(u32 c = 0; c + 1 < n.clause_begin.size(); c++)
    if(!covered[c])
      n.check_clauses.push_back(c);
  for(u32 v = 1; v < n.no_vars; v++)
    if(!n.fixed[v] && !open_seen[v])
      n.must_derive.push_back(v);
}

netlistt build_and_learn(ieee_floatt::rounding_modet rm, bool planted)
{
  netlistt n = build(rm, planted);
  learn_schedule(n);
  return n;
}

unsigned ieee_mul(unsigned x, unsigned y, ieee_floatt::rounding_modet rm)
{
  ieee_floatt a(ieee_float_spect::half_precision(), rm);
  ieee_floatt b(ieee_float_spect::half_precision(), rm);
  a.unpack(x);
  b.unpack(y);
  a *= b;
  // float_utilst::pack canonicalises NaN to +NaN with fraction 1
  return a.is_NaN() ? 0x7C01u : (unsigned)a.pack().to_ulong();
}

std::string hex(unsigned u)
{
  char buf[8];
  snprintf(buf, sizeof(buf), "0x%04X", u);
  return buf;
}

struct resultt
{
  std::uint64_t pairs = 0, mismatches = 0, bad = 0, fallbacks = 0;
  bool found = false;
  unsigned x = 0, y = 0, out_a = 0, out_b = 0;
};

/// Simulates the blocks b_i = i * stride mod 2^24 for i in
/// [first, first + count); stride is odd, so no block occurs twice.
/// If \p half, skips the blocks whose pairs all have x > y: when the second
/// circuit is the first with x and y swapped (swap_isomorphic), the check
/// of (x, y) is the check of (y, x).
resultt check_blocks(
  const netlistt &n,
  u32 first,
  u32 count,
  u32 stride,
  bool stop,
  bool half = false)
{
  PRECONDITION(!half || n.swap_isomorphic);
  simulatort sim(n);
  resultt r;
  for(u32 i = first; i < first + count; i++)
  {
    const u32 b = (i * stride) & 0xFFFFFF;
    if(half && (b >> 16) > (b & 0xFF)) // x >> 8 > y >> 8
      continue;
    sim.set_block(b);
    sim.eval();
    r.pairs += LANES;
    for(std::size_t w = 0; w < W; w++)
    {
      r.bad += __builtin_popcountll(sim.bad[w]);
      r.mismatches += __builtin_popcountll(sim.diff[w]);
      if(sim.diff[w] && !r.found)
      {
        const std::size_t lane = w * 64 + __builtin_ctzll(sim.diff[w]);
        const u32 p = b * LANES + lane;
        r.found = true;
        r.x = p >> 16;
        r.y = p & 0xFFFF;
        r.out_a = sim.output(0, lane);
        r.out_b = sim.output(1, lane);
      }
    }
    if(stop && r.found)
      break;
  }
  r.fallbacks = sim.fallbacks;
  return r;
}

void report(const resultt &r, ieee_floatt::rounding_modet rm)
{
  std::cout << "  pairs " << r.pairs << ", mismatches " << r.mismatches
            << ", non-functional lanes " << r.bad << ", fallback blocks "
            << r.fallbacks << '\n';
  if(r.found)
    std::cout << "  first mismatch: rm " << rm << " x " << hex(r.x) << " y "
              << hex(r.y) << ": first " << hex(r.out_a) << ", second "
              << hex(r.out_b) << "; ieee_floatt x*y "
              << hex(ieee_mul(r.x, r.y, rm)) << ", y*x "
              << hex(ieee_mul(r.y, r.x, rm)) << '\n';
}

void print_sizes(const netlistt &n, ieee_floatt::rounding_modet rm)
{
  std::cout << "rm " << rm << ": mul(x,y) " << n.vars_a << " vars "
            << n.clauses_a << " clauses; second circuit " << n.vars_b
            << " vars " << n.clauses_b << " clauses; " << n.unused_vars
            << " unused fresh vars; UP schedule " << n.schedule.size()
            << " steps (" << n.late_steps << " repeated); "
            << n.check_clauses.size()
            << " clauses not covered by it; swap-isomorphic "
            << n.swap_isomorphic << "\n";
}

void check_structure(const netlistt &n)
{
  REQUIRE(n.set_to_calls == 0);
  REQUIRE(n.set_equal_calls == 0);
  REQUIRE(n.input_constraints == 0);
}

const ieee_floatt::rounding_modet modes[] = {
  ieee_floatt::ROUND_TO_EVEN,
  ieee_floatt::ROUND_TO_MINUS_INF,
  ieee_floatt::ROUND_TO_PLUS_INF,
  ieee_floatt::ROUND_TO_ZERO,
  ieee_floatt::ROUND_TO_AWAY};

constexpr u32 STRIDE = 0x9E3779; // odd: a permutation of the blocks
constexpr u32 REDUCED_BLOCKS = 1u << 12;
} // namespace

TEST_CASE("binary16 multiplier circuit is symmetric", "[fmul_symmetry]")
{
  for(const auto rm : modes)
  {
    const netlistt n = build_and_learn(rm, false);
    print_sizes(n, rm);
    check_structure(n);
    REQUIRE(n.swap_isomorphic);

    // the simulator against ieee_floatt, 10^5 random pairs
    simulatort sim(n);
    std::mt19937 gen(1234 + rm);
    std::uniform_int_distribution<u32> dist(0, 0xFFFF);
    std::vector<u32> xs(LANES), ys(LANES);
    std::size_t checked = 0, wrong = 0, away_overflow = 0;
    while(checked < 100000)
    {
      for(std::size_t i = 0; i < LANES; i++)
      {
        xs[i] = dist(gen);
        ys[i] = dist(gen);
      }
      sim.set_pairs(xs, ys);
      sim.eval();
      REQUIRE(!sim.any_bad());
      for(std::size_t i = 0; i < LANES; i++, checked++)
      {
        const unsigned expected = ieee_mul(xs[i], ys[i], rm);
        const unsigned a = sim.output(0, i), b = sim.output(1, i);
        if(a == expected && b == expected)
          continue;
        // Known discrepancy, not a symmetry issue: float_utilst's
        // overflow_to_inf omits round_to_away, so the circuit rounds an
        // overflow to the largest finite value, ieee_floatt to infinity.
        if(
          rm == ieee_floatt::ROUND_TO_AWAY && a == b &&
          (expected & 0x7FFF) == 0x7C00 && a == (expected & 0x8000 | 0x7BFF) &&
          (xs[i] & 0x7C00) != 0x7C00 && (ys[i] & 0x7C00) != 0x7C00)
        {
          ++away_overflow;
          continue;
        }
        if(wrong++ == 0)
          std::cout << "  ieee mismatch: x " << hex(xs[i]) << " y "
                    << hex(ys[i]) << " circuit " << hex(a) << "/" << hex(b)
                    << " ieee " << hex(expected) << '\n';
      }
    }
    std::cout << "  ieee_floatt agreement: " << checked - wrong - away_overflow
              << "/" << checked << ", round-to-away overflow to max finite "
              << "instead of inf: " << away_overflow << " (fallback blocks "
              << sim.fallbacks << ")\n";
    REQUIRE(wrong == 0);

    // reduced symmetry check, blocks spread over the input space
    const auto start = std::chrono::steady_clock::now();
    const resultt r = check_blocks(n, 0, REDUCED_BLOCKS, STRIDE, false);
    const double secs =
      std::chrono::duration<double>(std::chrono::steady_clock::now() - start)
        .count();
    report(r, rm);
    std::cout << "  reduced check " << secs << " s, estimated 2^32 pass "
              << secs * ((1u << 24) / REDUCED_BLOCKS) << " s\n";
    REQUIRE(r.bad == 0);
    REQUIRE(r.mismatches == 0);

    // planted asymmetry: mul(x, y) vs mul(x, y ^ 1) must be told apart
    const netlistt planted = build_and_learn(rm, true);
    check_structure(planted);
    const resultt p = check_blocks(planted, 0, REDUCED_BLOCKS, STRIDE, true);
    std::cout << "  planted asymmetry found after " << p.pairs << " pairs: x "
              << hex(p.x) << " y " << hex(p.y) << " -> " << hex(p.out_a)
              << " vs " << hex(p.out_b) << '\n';
    REQUIRE(p.found);
    REQUIRE(p.bad == 0);
    REQUIRE(p.out_a == ieee_mul(p.x, p.y, rm));
    REQUIRE(p.out_b == ieee_mul(p.x, p.y ^ 1, rm));
  }
}

TEST_CASE(
  "binary16 multiplier circuit is symmetric, all pairs",
  "[.][exhaustive]")
{
  const char *env = std::getenv("FMUL_RM");
  REQUIRE(env != nullptr);
  const int mode = std::atoi(env);
  REQUIRE(mode >= 0);
  REQUIRE(mode <= 4);
  const auto rm = modes[mode];
  REQUIRE((int)rm == mode);
  const netlistt n = build_and_learn(rm, false);
  print_sizes(n, rm);
  check_structure(n);
  // FMUL_FULL=1: all 2^32 ordered pairs; default: the blocks with a pair
  // x <= y, which covers all pairs as the circuits are swap-isomorphic
  const bool half = std::getenv("FMUL_FULL") == nullptr;
  REQUIRE((!half || n.swap_isomorphic));
  const auto start = std::chrono::steady_clock::now();
  const resultt r = check_blocks(n, 0, 1u << 24, 1, false, half);
  const double secs =
    std::chrono::duration<double>(std::chrono::steady_clock::now() - start)
      .count();
  report(r, rm);
  std::cout << "  exhaustive check: " << r.pairs << " pairs in " << secs
            << " s\n";
  REQUIRE(
    r.pairs ==
    (half ? std::uint64_t{256} * 32896 * LANES : std::uint64_t{1} << 32));
  REQUIRE(r.bad == 0);
  REQUIRE(r.mismatches == 0);
}
