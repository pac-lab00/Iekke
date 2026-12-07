/*******************************************************************\

Module: Incremental SAT solving with Mallob (file JSON API)

\*******************************************************************/

/// \file
/// Each solve is one revision of an incremental Mallob job: the clauses
/// added since the previous solve are sent, the solvers keep everything
/// they learned. The JSON API has no assumptions, so set_assumptions with
/// a non-trivial literal is refused.

#ifndef CPROVER_SOLVERS_SAT_SATCHECK_MALLOB_H
#define CPROVER_SOLVERS_SAT_SATCHECK_MALLOB_H

#include "cnf.h"

#include <string>
#include <vector>

class satcheck_mallobt : public cnf_solvert
{
public:
  explicit satcheck_mallobt(message_handlert &message_handler);
  ~satcheck_mallobt() override;

  const std::string solver_text() override;
  tvt l_get(literalt a) const override;

  void lcnf(const bvt &bv) override;
  void set_assignment(literalt a, bool value) override;

  void set_assumptions(const bvt &_assumptions) override;
  bool has_set_assumptions() const override
  {
    return true;
  }
  bool has_is_in_conflict() const override
  {
    return false;
  }
  bool is_in_conflict(literalt) const override;

  // The clauses added from now on are the reduction suffix: Mallob solvers
  // that do not take the reduction role skip them (MALLOB_POR_FROM_CLAUSE).
  void mark_suffix()
  {
    por_from = (long)clauses_sent;
  }

protected:
  resultt do_prop_solve() override;

  void start();
  void submit(const std::string &json);
  std::string wait_result(const std::string &name);

  std::vector<int> pending;
  std::vector<signed char> model;
  std::string dir;
  int server_pid = -1;
  int revision = 0;
  std::size_t clauses_sent = 0;
  long por_from = -1;
};

#endif // CPROVER_SOLVERS_SAT_SATCHECK_MALLOB_H
