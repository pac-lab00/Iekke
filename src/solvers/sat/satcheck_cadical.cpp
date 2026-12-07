/*******************************************************************\

Module:

Author: Michael Tautschnig

\*******************************************************************/

#include "satcheck_cadical.h"

#include <util/exception_utils.h>
#include <util/invariant.h>
#include <util/narrow.h>
#include <util/threeval.h>

#ifdef HAVE_CADICAL

#include <cadical.hpp>

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>

// IEKKE_HEAT=file: conflict heat, the number of learned clauses each
// variable occurs in, written when the solver is destroyed (measurement).
struct heat_learnert : public CaDiCaL::Learner
{
  std::vector<unsigned> count;
  bool learning(int) override
  {
    return true;
  }
  // Also written every 60 s, so a run stopped by a timeout keeps its heat.
  std::chrono::steady_clock::time_point last = std::chrono::steady_clock::now();
  void dump() const
  {
    const std::string f = getenv("IEKKE_HEAT");
    {
      std::ofstream out(f + ".tmp");
      for(std::size_t v = 1; v < count.size(); ++v)
        if(count[v] != 0)
          out << v << ' ' << count[v] << '\n';
    }
    std::rename((f + ".tmp").c_str(), f.c_str());
  }
  void learn(int lit) override
  {
    if(lit == 0)
    {
      const auto now = std::chrono::steady_clock::now();
      if(now - last > std::chrono::seconds(60))
      {
        last = now;
        dump();
      }
      return;
    }
    const std::size_t v = lit < 0 ? -lit : lit;
    if(v >= count.size())
      count.resize(v + 1, 0);
    ++count[v];
  }
};
static heat_learnert *heat_learner = nullptr;

// IEKKE_ZONE=file (one variable per line, in priority order): decide the
// zone's variables first, always (a priority tier), phase IEKKE_ZONE_PHASE
// (1 = true, default; -1 = false). Steering only: the answer cannot change.
struct zone_propagatort : public CaDiCaL::ExternalPropagator
{
  std::vector<int> zone;
  std::vector<char> assigned;
  std::vector<int> trail;
  std::vector<std::size_t> levels;
  int phase = 1;
  std::size_t decisions = 0;
  void notify_assignment(const std::vector<int> &lits) override
  {
    for(int l : lits)
    {
      const std::size_t v = l < 0 ? -l : l;
      if(v >= assigned.size())
        assigned.resize(v + 1, 0);
      if(!assigned[v])
      {
        assigned[v] = 1;
        trail.push_back((int)v);
      }
    }
  }
  void notify_new_decision_level() override
  {
    levels.push_back(trail.size());
  }
  void notify_backtrack(size_t new_level) override
  {
    if(new_level >= levels.size())
      return;
    const std::size_t keep = levels[new_level];
    while(trail.size() > keep)
    {
      assigned[trail.back()] = 0;
      trail.pop_back();
    }
    levels.resize(new_level);
  }
  bool cb_check_found_model(const std::vector<int> &) override
  {
    return true;
  }
  int cb_decide() override
  {
    for(int v : zone)
      if((std::size_t)v >= assigned.size() || !assigned[v])
      {
        ++decisions;
        return phase * v;
      }
    return 0;
  }
  bool cb_has_external_clause(bool &) override
  {
    return false;
  }
  int cb_add_external_clause_lit() override
  {
    return 0;
  }
};
static zone_propagatort *zone_propagator = nullptr;

tvt satcheck_cadicalt::l_get(literalt a) const
{
  if(a.is_constant())
    return tvt(a.sign());

  tvt result;

  if(a.var_no() > narrow<unsigned>(solver->vars()))
    return tvt(tvt::tv_enumt::TV_UNKNOWN);

  // CaDiCaL >= 2: val(lit) returns lit when lit is true and -lit when it is
  // false, so the sign of val(-v) is not the truth of -v. Ask for the
  // variable and apply the literal's sign.
  const int val = solver->val(narrow<int>(a.var_no()));
  if(val>0)
    result = tvt(true);
  else if(val<0)
    result = tvt(false);
  else
    return tvt(tvt::tv_enumt::TV_UNKNOWN);

  return a.sign() ? !result : result;
}

const std::string satcheck_cadicalt::solver_text()
{
  return std::string("CaDiCaL ") + solver->version();
}

void satcheck_cadicalt::lcnf(const bvt &bv)
{
  for(const auto &lit : bv)
  {
    if(lit.is_true())
      return;
    else if(!lit.is_false())
      INVARIANT(lit.var_no() < no_variables(), "reject out of bound variables");
  }

  declare_variables();
  for(const auto &lit : bv)
  {
    if(!lit.is_false())
    {
      // add literal with correct sign
      solver->add(lit.dimacs());
    }
  }
  solver->add(0); // terminate clause

  if(solver_hardness)
  {
    // To map clauses to lines of program code, track clause indices in the
    // dimacs cnf output. Dimacs output is generated after processing
    // clauses to remove duplicates and clauses that are trivially true.
    // Here, a clause is checked to see if it can be thus eliminated. If
    // not, add the clause index to list of clauses in
    // solver_hardnesst::register_clause().
    static size_t cnf_clause_index = 0;
    bvt cnf;
    bool clause_removed = process_clause(bv, cnf);

    if(!clause_removed)
      cnf_clause_index++;

    solver_hardness->register_clause(
      bv, cnf, cnf_clause_index, !clause_removed);
  }

  clause_counter++;
}

propt::resultt satcheck_cadicalt::do_prop_solve()
{
  INVARIANT(status != statust::ERROR, "there cannot be an error");

  log.statistics() << (no_variables() - 1) << " variables, " << clause_counter
                   << " clauses" << messaget::eom;

  // if assumptions contains false, we need this to be UNSAT
  for(const auto &a : assumptions)
  {
    if(a.is_false())
    {
      log.status() << "got FALSE as assumption: instance is UNSATISFIABLE"
                   << messaget::eom;
      status = statust::UNSAT;
      return resultt::P_UNSATISFIABLE;
    }
  }

  declare_variables();
  if(zone_pending)
  {
    zone_pending = false;
    std::size_t n = 0;
    for(int v : zone_propagator->zone)
      if(v < narrow<int>(no_variables()))
      {
        solver->add_observed_var(v);
        ++n;
      }
    log.status() << "zone: " << n << " variables decided first" << messaget::eom;
  }
  for(const auto &a : assumptions)
    solver->assume(a.dimacs());

  switch(solver->solve())
  {
  case 10:
    log.status() << "SAT checker: instance is SATISFIABLE" << messaget::eom;
    status = statust::SAT;
    return resultt::P_SATISFIABLE;
  case 20:
    log.status() << "SAT checker: instance is UNSATISFIABLE" << messaget::eom;
    break;
  default:
    log.status() << "SAT checker: solving returned without solution"
                 << messaget::eom;
    throw analysis_exceptiont(
      "solving inside CaDiCaL SAT solver has been interrupted");
  }

  status = statust::UNSAT;
  return resultt::P_UNSATISFIABLE;
}

void satcheck_cadicalt::set_assignment(literalt a, bool value)
{
  INVARIANT(!a.is_constant(), "cannot set an assignment for a constant");
  INVARIANT(false, "method not supported");
}

satcheck_cadicalt::satcheck_cadicalt(message_handlert &message_handler)
  : cnf_solvert(message_handler), solver(new CaDiCaL::Solver())
{
  solver->set("quiet", 1);
  // CaDiCaL >= 2 may add its own variables (bounded variable addition) and
  // then requires user variables to be declared; CBMC numbers variables
  // itself, so switch BVA off and declare every variable before use.
  solver->set("factor", 0);
  // IEKKE_CADICAL_OPTS=name=value,...: diversify the search (measurement)
  if(const char *opts = getenv("IEKKE_CADICAL_OPTS"))
  {
    std::string all(opts), item;
    std::size_t i = 0;
    while(i <= all.size())
    {
      const std::size_t j = std::min(all.find(',', i), all.size());
      item = all.substr(i, j - i);
      const std::size_t eq = item.find('=');
      if(eq != std::string::npos &&
         !solver->set(item.substr(0, eq).c_str(), std::atoi(item.c_str() + eq + 1)))
        throw analysis_exceptiont("IEKKE_CADICAL_OPTS: bad option " + item);
      i = j + 1;
    }
  }
  if(const char *zf = getenv("IEKKE_ZONE"))
  {
    if(zone_propagator == nullptr)
    {
      zone_propagator = new zone_propagatort();
      if(const char *ph = getenv("IEKKE_ZONE_PHASE"))
        zone_propagator->phase = std::atoi(ph) < 0 ? -1 : 1;
      std::ifstream in(zf);
      int v;
      while(in >> v)
        zone_propagator->zone.push_back(v);
      if(zone_propagator->zone.empty())
        throw analysis_exceptiont("IEKKE_ZONE: empty zone file");
      solver->connect_external_propagator(zone_propagator);
      zone_pending = true;
    }
  }
  if(getenv("IEKKE_HEAT") != nullptr && heat_learner == nullptr)
  {
    heat_learner = new heat_learnert();
    solver->connect_learner(heat_learner);
  }
}

void satcheck_cadicalt::declare_variables()
{
  const int max_var = narrow<int>(no_variables()) - 1;
  if(max_var > solver->vars())
    solver->declare_more_variables(max_var - solver->vars());
}

satcheck_cadicalt::~satcheck_cadicalt()
{
  if(zone_propagator != nullptr)
  {
    log.status() << "zone: " << zone_propagator->decisions
                 << " decisions taken from the zone" << messaget::eom;
    solver->disconnect_external_propagator();
    delete zone_propagator;
    zone_propagator = nullptr;
  }
  if(heat_learner != nullptr)
  {
    solver->disconnect_learner();
    heat_learner->dump();
    delete heat_learner;
    heat_learner = nullptr;
  }
  delete solver;
}

void satcheck_cadicalt::set_assumptions(const bvt &bv)
{
  // We filter out 'true' assumptions which cause spurious results with CaDiCaL.
  assumptions.clear();
  for(const auto &assumption : bv)
  {
    if(!assumption.is_true())
    {
      assumptions.push_back(assumption);
    }
  }
}

bool satcheck_cadicalt::is_in_conflict(literalt a) const
{
  return solver->failed(a.dimacs());
}

#endif
