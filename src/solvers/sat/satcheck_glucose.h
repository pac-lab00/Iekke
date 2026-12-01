/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/


#ifndef CPROVER_SOLVERS_SAT_SATCHECK_GLUCOSE_H
#define CPROVER_SOLVERS_SAT_SATCHECK_GLUCOSE_H

#include "cnf.h"

#include <solvers/hardness_collector.h>

#include <memory>
#include <map>
#include <vector>

// Select one: basic solver or with simplification.
// Note that the solver with simplifier isn't really robust
// when used incrementally, as variables may disappear
// unless set to 'frozen'.

namespace Glucose // NOLINT(readability/namespace)
{
class Solver; // NOLINT(readability/identifiers)
class SimpSolver; // NOLINT(readability/identifiers)
}

template <typename T>
class satcheck_glucose_baset : public cnf_solvert, public hardness_collectort
{
public:
  explicit satcheck_glucose_baset(message_handlert &message_handler);
  /// A default destructor defined in the `.cpp` is used to ensure the
  /// unique_ptr to the solver is correctly destroyed.
  ~satcheck_glucose_baset() override;

  tvt l_get(literalt a) const override;

  void lcnf(const bvt &bv) override;
  void set_assignment(literalt a, bool value) override;

  void set_por_variable(literalt a) override;
  void set_probe_class(literalt a, int c) override;
  void set_owner(literalt a, int o) override
  {
    if(a.is_constant())
      return;
    if(var_owner.size() <= a.var_no())
      var_owner.resize(a.var_no() + 1, -2);
    var_owner[a.var_no()] = o;
  }
  int get_owner(literalt a) const override
  {
    return a.is_constant() || a.var_no() >= var_owner.size() ? -3 : var_owner[a.var_no()];
  }

  // extra MiniSat feature: solve with assumptions
  void set_assumptions(const bvt &_assumptions) override;

  // extra MiniSat feature: default branching decision
  void set_polarity(literalt a, bool value);

  bool is_in_conflict(literalt a) const override;
  bool has_set_assumptions() const override
  {
    return true;
  }
  bool has_is_in_conflict() const override
  {
    return true;
  }

protected:
  resultt do_prop_solve() override;

  std::unique_ptr<T> solver;

  void add_variables();
  bvt assumptions;

  // LAZYPO_SHUFFLE_SEED=s: clauses are kept back and handed to Glucose in an
  // order shuffled with seed s just before each solve. Same clauses, same
  // variables: only the order the solver sees changes (measurement of the
  // solver's sensitivity to clause order).
  struct pendingt
  {
    double first;
    bvt second;
    bool por;
  };
  std::vector<pendingt> pending_clauses;
  // LAZYPO_THREAD_SPLIT: per variable, -2 unseen, t if all its clauses come from
  // thread t's statements, -1 (interface) otherwise; clauses per origin
  std::vector<int> var_owner;
  std::map<int, std::size_t> clauses_by_origin;
  void note_origin(const bvt &bv, int origin);
  // LAZYPO_LAZY_GLOBAL (with LAZYPO_SPLIT_PAIR): clauses of global origin (-1)
  // are held back; after each SAT answer the falsified ones are added and the
  // solver runs again (UNSAT without them is UNSAT with them)
  std::vector<bvt> deferred_clauses;
  // LAZYPO_LAZY_GROUP: statement each held-back clause comes from; a violated
  // clause brings back every clause of its statement
  std::vector<unsigned long> deferred_step;
  std::size_t lazy_rounds = 0, lazy_added = 0;
  void flush_pending_clauses();
};

class satcheck_glucose_no_simplifiert:
  public satcheck_glucose_baset<Glucose::Solver>
{
public:
  using satcheck_glucose_baset<Glucose::Solver>::satcheck_glucose_baset;
  const std::string solver_text() override;
};

class satcheck_glucose_simplifiert:
  public satcheck_glucose_baset<Glucose::SimpSolver>
{
public:
  using satcheck_glucose_baset<Glucose::SimpSolver>::satcheck_glucose_baset;
  const std::string solver_text() override;
  void set_frozen(literalt a) override;
  bool is_eliminated(literalt a) const;
};

#endif // CPROVER_SOLVERS_SAT_SATCHECK_GLUCOSE_H
