/*******************************************************************\

Module: Abstraction Refinement Loop

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Abstraction Refinement Loop

#ifndef CPROVER_SOLVERS_REFINEMENT_BV_REFINEMENT_H
#define CPROVER_SOLVERS_REFINEMENT_BV_REFINEMENT_H

#include <solvers/flattening/bv_pointers.h>
#include <solvers/refinement/dyadic_interval.h>

#include <array>
#include <cstddef>
#include <map>
#include <optional>
#include <set>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

#define MAX_STATE 10000

class bv_refinementt : public bv_pointerst
{
private:
  struct configt
  {
    bool output_xml = false;
    /// Max number of times we refine a formula node
    unsigned max_node_refinement = 5;
    /// Enable array refinement
    bool refine_arrays = true;
    /// Enable arithmetic refinement
    bool refine_arithmetic = true;
    /// Enforce functional consistency between the approximations of the same
    /// operator: approximations with identical operand literals share one
    /// result, and approximations whose operands have equal values in a model
    /// get equal results (lemmas are added lazily).
    bool refine_congruence = false;
    /// With refine_congruence, also match commutative operations (integer *,
    /// float + and * with a constant valid rounding mode) on swapped operand
    /// values and emit crosswise congruence lemmas.
    bool refine_congruence_comm = false;
    /// For integer multiplication, division and remainder, add point lemmas
    /// (like for floating-point operations, up to max_node_refinement of
    /// them) before the exact circuit
    bool refine_int_point = false;
    /// Do not abstract floating-point operations with a trivial constant
    /// operand (0, infinity, NaN, or an exact power of two where that makes
    /// the operation exact)
    bool refine_trivial_bypass = false;
    /// In each refinement iteration, do not refine an approximation that has
    /// an operand which is the result of an approximation refined earlier in
    /// the same iteration
    bool refine_topo_taint = false;
    /// Enable adaptive dyadic/mantissa multi-resolution refinement
    bool refine_dyadic = false;
    /// Initial MSB / mantissa prefix depth (defaults to 0 for float, 3 for int)
    std::optional<unsigned> dyadic_initial_bits;
    /// Number of MSB / mantissa bits added per local cell split
    unsigned dyadic_step_bits = 3;
    /// Maximum local cell splits per binary/ternary operator before fallback
    unsigned max_dyadic_splits = 64;
    /// True if max_dyadic_splits was explicitly overridden on the CLI
    bool max_dyadic_splits_explicit = false;
    /// Enable under-approximation operand zero-clamping in dyadic mode
    bool dyadic_underapprox = false;
    /// Target libm ULP tolerance for non-sqrt <math.h> transcendentals (0 = CR-libm)
    unsigned dyadic_libm_ulp = 2;
    /// Enable structural/commutative EUF congruence sharing (ablation flag)
    bool dyadic_congruence = true;
    /// Enable 1st-order shift-and-add linear (M=2) wavelet bounds (ablation flag)
    bool dyadic_linear = true;
    /// Enable lazy (witness-driven) functional-consistency lemmas between
    /// approximations whose operand literals differ but whose operand values
    /// coincide in a SAT witness (ablation flag)
    bool dyadic_lazy_congruence = true;
    /// Let the lazy congruence lemmas also relate commuted operands of
    /// integer mult/plus and floatbv mult/plus (x*y vs y'*x') (ablation flag)
    bool dyadic_lazy_commutative = true;
    /// Refine integer multiplications with exact low-bit slices when a
    /// spurious witness disagrees in its low bits (see dyadic_lsb.h)
    bool dyadic_lsb_cells = false;
    /// Assert exact IEEE class/sign lemmas for abstracted floatbv
    /// plus/minus/mult/div up front (see float_class_lemmas.h)
    bool dyadic_class_lemmas = false;
  };

public:
  struct infot : public configt
  {
    const namespacet *ns = nullptr;
    propt *prop = nullptr;
    message_handlert *message_handler = nullptr;
  };

  explicit bv_refinementt(const infot &info);

  decision_proceduret::resultt dec_solve(const exprt &) override;

  const bvt &convert_bv(
    const exprt &expr,
    std::optional<std::size_t> expected_width = {}) override;

  std::string decision_procedure_text() const override
  {
    return "refinement loop with " + prop.solver_text();
  }

protected:
  // Refine array
  void finish_eager_conversion_arrays() override;

  // Refine arithmetic
  bvt convert_mult(const mult_exprt &expr) override;
  bvt convert_div(const div_exprt &expr) override;
  bvt convert_mod(const mod_exprt &expr) override;
  bvt convert_floatbv_op(const ieee_float_op_exprt &) override;
  bvt convert_floatbv_fma(const floatbv_fma_exprt &) override;
  bvt convert_function_application(
    const function_application_exprt &expr) override;

private:
  // the list of operator approximations
  struct approximationt final
  {
  public:
    explicit approximationt(std::size_t _id_nr)
      : no_operands(0), under_state(0), over_state(0), id_nr(_id_nr)
    {
    }

    exprt expr;
    std::size_t no_operands;

    bvt op0_bv, op1_bv, op2_bv, rm_bv, result_bv;
    mp_integer op0_value, op1_value, op2_value, rm_value, result_value;

    std::vector<exprt> under_assumptions;
    std::vector<exprt> over_assumptions;

    // the kind of under- or over-approximation
    unsigned under_state, over_state;

    // Dyadic multi-resolution refinement state (used when config_.refine_dyadic)
    struct emitted_boxt
    {
      bool is_float = false;
      bool has_rm = false;
      mp_integer rm = 0;
      std::size_t n = 0;
      std::array<float_dyadic_cellt, 3> float_cells;
      std::array<int_dyadic_cellt, 2> int_cells;
    };

    std::set<dyadic_cell_keyt> emitted_cells;
    std::vector<emitted_boxt> emitted_boxes;
    unsigned dyadic_splits = 0;
    unsigned fine_splits = 0;
    unsigned full_depth_splits = 0;
    unsigned deep_splits = 0;
    unsigned max_depth_reached = 0;
    bool fell_back_to_circuit = false;
    literalt cell_active_lit = const_literal(true);
    std::vector<std::size_t> upstream_deps;
    /// Width of the widest LSB slice lemma asserted (--dyadic-lsb-cells)
    std::size_t lsb_k = 0;
    unsigned lsb_lemmas = 0;
    /// The LSB route reached k = width, i.e., the exact circuit
    bool lsb_exact = false;

    std::array<std::vector<exprt>, 3> operand_under_assumptions;
    std::array<unsigned, 3> operand_under_free_bits = {0, 0, 0};
    std::array<bool, 3> operand_under_sign_exp_free = {false, false, false};

    const bvt &operand_bv(std::size_t idx) const
    {
      switch(idx)
      {
      case 0:
        return op0_bv;
      case 1:
        return op1_bv;
      case 2:
        return op2_bv;
      default:
        UNREACHABLE;
      }
    }

    std::string as_string() const;

    void add_over_assumption(literalt l);
    void add_under_assumption(literalt l);

    std::size_t id_nr;
  };

  resultt prop_solve();
  approximationt &add_approximation(const exprt &expr, bvt &bv);
  bool conflicts_with(approximationt &approximation);
  void check_SAT(approximationt &approximation);
  void check_UNSAT(approximationt &approximation);
  void initialize(approximationt &approximation);
  void add_class_lemmas(const approximationt &approximation);
  void get_values(approximationt &approximation);
  void check_SAT();
  void check_UNSAT();
  void arrays_overapproximated();
  void freeze_lazy_constraints();
  approximationt &new_approximation(const exprt &expr, bvt &bv);
  bool shares_result(const exprt &expr);
  bool add_congruence_lemmas();
  void report_congruence();
  void check_SAT_topo_taint();
  void log_dyadic_statistics() const;
  std::size_t lsb_refinement_width(
    const approximationt &a,
    const mp_integer &exact_raw,
    std::size_t width) const;
  void emit_lsb_lemma(approximationt &a, std::size_t k);
  bool add_lazy_congruence_lemmas();
  bool is_lazy_commutative(const approximationt &a) const;
  bool is_witness_covered(const approximationt &a) const;
  void rebuild_topo_order();
  void record_bv_dep_group(const bvt &bv, std::size_t group_id);
  std::size_t get_or_create_dep_group(const std::vector<std::size_t> &ids);

  // MEMBERS

  struct approx_cache_keyt
  {
    irep_idt op_tag;
    irep_idt type_id;
    std::size_t width = 0;
    std::vector<unsigned> rm_lits;
    std::vector<std::vector<unsigned>> op_lits;

    bool operator<(const approx_cache_keyt &other) const
    {
      if(op_tag != other.op_tag)
        return op_tag < other.op_tag;
      if(type_id != other.type_id)
        return type_id < other.type_id;
      if(width != other.width)
        return width < other.width;
      if(rm_lits != other.rm_lits)
        return rm_lits < other.rm_lits;
      return op_lits < other.op_lits;
    }
  };

  struct approx_cache_entryt
  {
    bvt result_bv;
    std::size_t approx_id = 0;
  };

  bool progress;
  std::list<approximationt> approximations;
  std::map<approx_cache_keyt, approx_cache_entryt> approx_cache;
  std::size_t congruence_hits = 0;
  std::set<std::tuple<std::size_t, std::size_t, mp_integer>>
    lazy_congruence_pairs;
  std::size_t lazy_congruence_lemmas = 0;
  std::set<std::tuple<std::size_t, std::size_t, mp_integer>>
    lazy_commutative_pairs;
  std::size_t lazy_commutative_lemmas = 0;
  std::size_t class_lemma_ops = 0;
  std::size_t class_lemma_clauses = 0;
  std::unordered_map<unsigned, std::size_t> var_to_dep_group;
  std::vector<std::vector<std::size_t>> dep_groups;
  std::vector<std::size_t> singleton_dep_group;
  std::vector<std::size_t> dep_trail;
  unsigned convert_bv_depth = 0;
  std::vector<approximationt *> approx_by_id;
  std::vector<approximationt *> topo_order;

  /// Structural sharing of approximations (--refine-congruence): operator,
  /// type and the literals of the operands (sorted for commutative operators)
  struct approximation_keyt
  {
    irep_idt id;
    typet type;
    std::vector<std::vector<unsigned>> operands;

    bool operator<(const approximation_keyt &other) const
    {
      if(id != other.id)
        return id < other.id;
      if(type != other.type)
        return type < other.type;
      return operands < other.operands;
    }
  };
  std::map<approximation_keyt, approximationt *> approximation_cache;
  /// Identifies a congruence lemma for a pair of approximations: their ids
  /// and, if the rounding mode is not a constant, the rounding mode of the
  /// model (the lemma's premise fixes it, so each rounding mode needs its
  /// own lemma); -1 otherwise.
  using congruence_pair_keyt = std::tuple<std::size_t, std::size_t, mp_integer>;
  static congruence_pair_keyt
  congruence_pair_key(const approximationt &a, const approximationt &b);
  /// Pairs of approximations that already have a congruence lemma for the
  /// operands in the same order
  std::set<congruence_pair_keyt> congruence_pairs;
  /// Pairs of approximations that already have a congruence lemma for the
  /// operands of a commutative operation in the opposite order
  std::set<congruence_pair_keyt> congruence_comm_pairs;
  std::size_t congruence_sharing_hits = 0;
  std::size_t congruence_lemmas = 0;
  std::size_t congruence_comm_lemmas = 0;
  /// --refine-topo-taint: for each approximation (by id) the approximations
  /// one of whose operands is its result, for the first
  /// topo_dependencies_computed approximations
  std::vector<std::vector<std::size_t>> topo_dependencies;
  std::size_t topo_dependencies_computed = 0;

protected:
  // use gui format
  configt config_;
};

#endif // CPROVER_SOLVERS_REFINEMENT_BV_REFINEMENT_H
