/*******************************************************************\

Module: Abstraction Refinement Loop

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Abstraction Refinement Loop

#ifndef CPROVER_SOLVERS_REFINEMENT_BV_REFINEMENT_H
#define CPROVER_SOLVERS_REFINEMENT_BV_REFINEMENT_H

#include <solvers/flattening/bv_pointers.h>

#include <map>
#include <set>
#include <utility>
#include <vector>

#define MAX_STATE 10000

class bv_refinementt:public bv_pointerst
{
private:
  struct configt
  {
    bool output_xml = false;
    /// Max number of times we refine a formula node
    unsigned max_node_refinement=5;
    /// Enable array refinement
    bool refine_arrays=true;
    /// Enable arithmetic refinement
    bool refine_arithmetic=true;
    /// Enforce functional consistency between approximations of the same
    /// operator: approximations with identical operand literals share one
    /// result, and equal operand values imply equal results (added lazily)
    bool refine_congruence = false;
    /// With refine_congruence: also match commutative operations (integer
    /// multiplication, floating-point addition and multiplication with a
    /// constant rounding mode) whose operand values are swapped, and add the
    /// crosswise lemma (a.op0 == b.op1 && a.op1 == b.op0) => a.result == b.result
    bool refine_congruence_comm = false;
    /// Experiment only: start each approximation without the operands-zero
    /// under-approximation (as the dyadic fork does by default)
    bool refine_underapprox = true;
    /// Experiment only: for integer multiplication, division and remainder
    /// add point lemmas (like for floating-point operations, up to
    /// max_node_refinement of them) before the exact circuit
    bool refine_int_point = false;
    /// Experiment only: no abstraction of floating-point operations with a
    /// trivial constant operand (0, infinity, NaN, power of two where exact)
    bool refine_trivial_bypass = false;
    /// Experiment only: in each refinement iteration, first refine only the
    /// approximations that do not depend on an approximation refined in the
    /// same iteration
    bool refine_topo_taint = false;
    /// Experiment only: run the SAT preprocessor once, not before every
    /// refinement iteration (as the dyadic fork does)
    bool refine_one_shot_simplifier = false;
  };
public:
  struct infot:public configt
  {
    const namespacet *ns=nullptr;
    propt *prop=nullptr;
    message_handlert *message_handler = nullptr;
  };

  explicit bv_refinementt(const infot &info);

  decision_proceduret::resultt dec_solve(const exprt &) override;

  std::string decision_procedure_text() const override
  {
    return "refinement loop with "+prop.solver_text();
  }

protected:

  // Refine array
  void finish_eager_conversion_arrays() override;

  // Refine arithmetic
  bvt convert_mult(const mult_exprt &expr) override;
  bvt convert_div(const div_exprt &expr) override;
  bvt convert_mod(const mod_exprt &expr) override;
  bvt convert_floatbv_op(const ieee_float_op_exprt &) override;

private:
  // the list of operator approximations
  struct approximationt final
  {
  public:
    explicit approximationt(std::size_t _id_nr):
      no_operands(0),
      under_state(0),
      over_state(0),
      id_nr(_id_nr)
    {
    }

    exprt expr;
    std::size_t no_operands;

    bvt op0_bv, op1_bv, op2_bv, result_bv;
    mp_integer op0_value, op1_value, op2_value, result_value;

    std::vector<exprt> under_assumptions;
    std::vector<exprt> over_assumptions;

    // the kind of under- or over-approximation
    unsigned under_state, over_state;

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
  void get_values(approximationt &approximation);
  void check_SAT();
  void check_UNSAT();
  void arrays_overapproximated();
  void freeze_lazy_constraints();
  approximationt &new_approximation(const exprt &expr, bvt &bv);
  bool add_congruence_lemmas();
  bool add_congruence_lemmas_comm();
  void check_SAT_topo_taint();

  // MEMBERS

  bool progress;
  std::list<approximationt> approximations;

  /// Structural sharing of approximations: operator, type and the literals of
  /// the operands (sorted for commutative operators)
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
  /// Pairs of approximations (by id) that already have a congruence lemma
  std::set<std::pair<std::size_t, std::size_t>> congruence_pairs;
  std::size_t congruence_sharing_hits = 0;
  std::size_t congruence_lemmas = 0;
  /// Pairs of approximations that already have a crosswise commutative lemma
  std::set<std::pair<std::size_t, std::size_t>> congruence_comm_pairs;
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
