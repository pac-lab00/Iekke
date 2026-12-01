/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "satcheck_glucose.h"

#include <stack>

#include <algorithm>
#include <fstream>
#include <cstdlib>
#include <random>
#include <set>
#include <string>

#include <util/clause_order.h>
#include <util/invariant.h>
#include <util/make_unique.h>
#include <util/threeval.h>

#include <core/Solver.h>
#include <simp/SimpSolver.h>

#ifndef HAVE_GLUCOSE
#error "Expected HAVE_GLUCOSE"
#endif

void convert(const bvt &bv, Glucose::vec<Glucose::Lit> &dest)
{
  dest.capacity(bv.size());

  for(const auto &literal : bv)
  {
    if(!literal.is_false())
      dest.push(Glucose::mkLit(literal.var_no(), literal.sign()));
  }
}

template<typename T>
tvt satcheck_glucose_baset<T>::l_get(literalt a) const
{
  if(a.is_true())
    return tvt(true);
  else if(a.is_false())
    return tvt(false);

  tvt result;

  if(a.var_no()>=(unsigned)solver->model.size())
    return tvt(tvt::tv_enumt::TV_UNKNOWN);

  using Glucose::lbool;

  if(solver->model[a.var_no()]==l_True)
    result=tvt(true);
  else if(solver->model[a.var_no()]==l_False)
    result=tvt(false);
  else
    return tvt(tvt::tv_enumt::TV_UNKNOWN);

  if(a.sign())
    result=!result;

  return result;
}

template<typename T>
void satcheck_glucose_baset<T>::set_polarity(literalt a, bool value)
{
  PRECONDITION(!a.is_constant());

  try
  {
    add_variables();
    solver->setPolarity(a.var_no(), value);
  }
  catch(Glucose::OutOfMemoryException)
  {
    log.error() << "SAT checker ran out of memory" << messaget::eom;
    status = statust::ERROR;
    throw std::bad_alloc();
  }
}

const std::string satcheck_glucose_no_simplifiert::solver_text()
{
  return "Glucose Syrup without simplifier";
}

const std::string satcheck_glucose_simplifiert::solver_text()
{
  return "Glucose Syrup with simplifier";
}

template <typename T>
void satcheck_glucose_baset<T>::set_por_variable(literalt a)
{
  if(a.is_constant())
    return;

  // The variable may not exist yet if no clause has mentioned it so far.
  add_variables();

  if(a.var_no() < (unsigned)solver->nVars())
    solver->setPORVar(a.var_no(), true);
}

template <typename T>
void satcheck_glucose_baset<T>::set_probe_class(literalt a, int c)
{
  if(a.is_constant())
    return;
  add_variables();
  if(a.var_no() < (unsigned)solver->nVars())
    solver->setProbeClass(a.var_no(), c);
}

template<typename T>
void satcheck_glucose_baset<T>::add_variables()
{
  while((unsigned)solver->nVars()<no_variables())
    solver->newVar();
}

template<typename T>
void satcheck_glucose_baset<T>::lcnf(const bvt &bv)
{
  try
  {
    add_variables();

    for(const auto &literal : bv)
    {
      if(literal.is_true())
        return;
      else if(!literal.is_false())
      {
        INVARIANT(
          literal.var_no() < (unsigned)solver->nVars(),
          "variable not added yet");
      }
    }

    static const char *const shuffle_seed = getenv("LAZYPO_SHUFFLE_SEED");
    static const bool thread_split = getenv("LAZYPO_THREAD_SPLIT") != nullptr;
    if(thread_split)
      note_origin(bv, clause_order::thread);
    static const bool dump_feed = getenv("LAZYPO_DUMP_FEED") != nullptr;
    static const bool lazy_global = getenv("LAZYPO_LAZY_GLOBAL") != nullptr;
    if(lazy_global && clause_order::thread == -1)
    {
      add_variables();
      for(const auto &l : bv)
        if(!l.is_constant())
          this->set_frozen(l); // the simplifier must keep its variables
      deferred_clauses.push_back(bv);
      deferred_step.push_back(clause_order::step);
      clause_counter++;
      return;
    }
    if(shuffle_seed != nullptr || clause_order::enabled() || dump_feed)
      pending_clauses.push_back({clause_order::key, bv, clause_order::por});
    else
    {
      // Note the underscore.
      // Add a clause to the solver without making a superfluous internal copy.
      Glucose::vec<Glucose::Lit> c;
      convert(bv, c);
      solver->next_clause_por = clause_order::por;
      solver->addClause_(c);
      solver->next_clause_por = false;
    }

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
  catch(Glucose::OutOfMemoryException)
  {
    log.error() << "SAT checker ran out of memory" << messaget::eom;
    status = statust::ERROR;
    throw std::bad_alloc();
  }
}

template <typename T>
void satcheck_glucose_baset<T>::note_origin(const bvt &bv, int origin)
{
  ++clauses_by_origin[origin];
  for(const auto &l : bv)
  {
    if(l.is_constant())
      continue;
    const std::size_t v = l.var_no();
    if(var_owner.size() <= v)
      var_owner.resize(v + 1, -2);
    int &o = var_owner[v];
    if(o == -2)
      o = origin;
    else if(o != origin)
    {
      static const bool pairs = getenv("LAZYPO_SPLIT_PAIR") != nullptr;
      // threads covered by an owner: t, or t and u of a pair; -1 = all
      auto cover = [](int x, std::set<int> &s) {
        if(x < 0) return false;
        if(x >= 3000 && x < 4000) { s.insert((x - 3000) / 100); s.insert((x - 3000) % 100); }
        else s.insert(x);
        return true;
      };
      std::set<int> s;
      if(pairs && cover(o, s) && cover(origin, s) && s.size() <= 2)
        o = s.size() == 1 ? *s.begin() : 3000 + 100 * *s.begin() + *s.rbegin();
      else
        o = -1;
    }
  }
}

template <typename T>
void satcheck_glucose_baset<T>::flush_pending_clauses()
{
  if(pending_clauses.empty())
    return;
  const char *const seed = getenv("LAZYPO_SHUFFLE_SEED");
  if(clause_order::enabled() && getenv("LAZYPO_INTERLEAVE_DEBUG") != nullptr)
  {
    // where the constraint clauses (fractional key) are, before and after
    std::size_t n = 0;
    double before = 0;
    for(std::size_t i = 0; i < pending_clauses.size(); ++i)
      if(pending_clauses[i].first != (double)(long)pending_clauses[i].first)
      {
        ++n;
        before += (double)i / pending_clauses.size();
      }
    auto sorted = pending_clauses;
    std::stable_sort(sorted.begin(), sorted.end(),
      [](const pendingt &a, const pendingt &b) {
        return a.first < b.first;
      });
    double after = 0;
    for(std::size_t i = 0; i < sorted.size(); ++i)
      if(sorted[i].first != (double)(long)sorted[i].first)
        after += (double)i / sorted.size();
    log.statistics() << "interleave: " << pending_clauses.size() << " clauses, "
                     << n << " from constraints with an anchor; mean relative "
                     << "position " << (n ? before / n : 0) << " -> "
                     << (n ? after / n : 0) << messaget::eom;
  }
  if(clause_order::enabled())
    std::stable_sort(
      pending_clauses.begin(),
      pending_clauses.end(),
      [](const pendingt &a, const pendingt &b) {
        return a.first < b.first;
      });
  else if(seed != nullptr)
  {
    std::mt19937_64 rng(std::stoull(seed));
    std::shuffle(pending_clauses.begin(), pending_clauses.end(), rng);
  }
  // LAZYPO_DUMP_FEED=file: the clauses in the order the solver gets them
  // (one per line, signed variable numbers); LAZYPO_DUMP_ONLY: stop here
  if(const char *dump = getenv("LAZYPO_DUMP_FEED"))
  {
    std::ofstream out(dump);
    for(const auto &kc : pending_clauses)
    {
      for(const auto &l : kc.second)
        if(!l.is_constant())
          out << (l.sign() ? -(long)l.var_no() : (long)l.var_no()) << ' ';
      out << "0\n";
    }
    out.close();
    // <file>.own: the owner of every variable (one "var owner" per line)
    std::ofstream own(std::string(dump) + ".own");
    for(std::size_t v = 1; v < var_owner.size(); ++v)
      own << v << " " << var_owner[v] << "\n";
    own.close();
    if(getenv("LAZYPO_DUMP_ONLY") != nullptr)
      std::exit(0);
  }
  for(const auto &kc : pending_clauses)
  {
    const bvt &bv = kc.second;
    solver->next_clause_por = kc.por;
    Glucose::vec<Glucose::Lit> c;
    convert(bv, c);
    solver->addClause_(c);
  }
  solver->next_clause_por = false;
  pending_clauses.clear();
  pending_clauses.shrink_to_fit();
}

template <typename T>
propt::resultt satcheck_glucose_baset<T>::do_prop_solve()
{
  PRECONDITION(status != statust::ERROR);

  add_variables();
  flush_pending_clauses();
  if(getenv("LAZYPO_THREAD_SPLIT") != nullptr)
  {
    std::map<int, std::size_t> vars_by_owner;
    for(std::size_t v = 0; v < var_owner.size(); ++v)
    {
      ++vars_by_owner[var_owner[v]];
      if(v < (std::size_t)solver->nVars())
        solver->setOwner((Glucose::Var)v, var_owner[v]);
    for(std::size_t v = 0; v < var_owner.size(); ++v)
      if(var_owner[v] >= 10000 && (var_owner[v] - 10000) % 100 + 1 > solver->rr_threads)
        solver->rr_threads = (var_owner[v] - 10000) % 100 + 1;
    }
    auto &st = log.statistics();
    st << "thread split: variables by owner";
    for(const auto &o : vars_by_owner)
      st << " " << (o.first == -1 ? std::string("global") : o.first == -2 ? std::string("unseen") : o.first == -5 ? std::string("common") : o.first >= 3000 && o.first < 4000 ? "P" + std::to_string((o.first - 3000) / 100) + "-" + std::to_string((o.first - 3000) % 100) : "T" + std::to_string(o.first)) << "=" << o.second;
    st << "; clauses by origin";
    for(const auto &o : clauses_by_origin)
      st << " " << (o.first == -1 ? std::string("global") : o.first >= 3000 && o.first < 4000 ? "P" + std::to_string((o.first - 3000) / 100) + "-" + std::to_string((o.first - 3000) % 100) : "T" + std::to_string(o.first)) << "=" << o.second;
    st << messaget::eom;
  }

  // We start counting at 1, thus there is one variable fewer.
  log.statistics() << (no_variables() - 1) << " variables, "
                   << solver->nClauses() << " clauses" << messaget::eom;

  try
  {
    add_variables();

    if(!solver->okay())
    {
      log.status() << "SAT checker inconsistent: instance is UNSATISFIABLE"
                   << messaget::eom;
    }
    else
    {
      // if assumptions contains false, we need this to be UNSAT
      bool has_false = false;

      for(const auto &literal : assumptions)
      {
        if(literal.is_false())
          has_false = true;
      }

      if(has_false)
      {
        log.status() << "got FALSE as assumption: instance is UNSATISFIABLE"
                     << messaget::eom;
      }
      else
      {
        Glucose::vec<Glucose::Lit> solver_assumptions;
        convert(assumptions, solver_assumptions);

        bool sat_result = solver->solve(solver_assumptions);
        // LAZYPO_LAZY_GLOBAL: add the held-back clauses the model falsifies
        while(sat_result && !deferred_clauses.empty())
        {
          ++lazy_rounds;
          static const bool group = getenv("LAZYPO_LAZY_GROUP") != nullptr;
          if(lazy_rounds == 1 && getenv("LAZYPO_LAZY_DEBUG")) log.statistics() << "lazy groups at start: " << std::set<unsigned long>(deferred_step.begin(), deferred_step.end()).size() << messaget::eom;
          std::set<unsigned long> violated_steps;
          std::vector<bool> violated(deferred_clauses.size(), false);
          for(std::size_t k = 0; k < deferred_clauses.size(); ++k)
          {
            bool satisfied = false;
            for(const auto &l : deferred_clauses[k])
            {
              if(l.is_true()) { satisfied = true; break; }
              if(l.is_false()) continue;
              const Glucose::lbool v = solver->model[l.var_no()];
              if((v == l_True) != l.sign()) { satisfied = true; break; }
            }
            if(!satisfied)
            {
              violated[k] = true;
              violated_steps.insert(deferred_step[k]);
            }
          }
          std::vector<bvt> keep;
          std::vector<unsigned long> keep_step;
          std::size_t added = 0;
          for(std::size_t k = 0; k < deferred_clauses.size(); ++k)
          {
            const bvt &bv = deferred_clauses[k];
            const bool satisfied =
              !violated[k] && !(group && violated_steps.count(deferred_step[k]));
            if(satisfied)
            {
              keep.push_back(bv);
              keep_step.push_back(deferred_step[k]);
            }
            else
            {
              Glucose::vec<Glucose::Lit> c;
              convert(bv, c);
              solver->addClause_(c);
              ++added;
            }
          }
          lazy_added += added;
          deferred_clauses.swap(keep);
          deferred_step.swap(keep_step);
          if(added == 0)
            break; // the model satisfies everything: a real model
          sat_result = solver->okay() && solver->solve(solver_assumptions);
        }
        if(getenv("LAZYPO_LAZY_GLOBAL") != nullptr)
          log.statistics() << "lazy global: " << lazy_rounds << " rounds, "
                           << lazy_added << " clauses added, " << deferred_clauses.size()
                           << " never needed, " << std::set<unsigned long>(deferred_step.begin(), deferred_step.end()).size() << " groups left" << messaget::eom;

        // Split the decision count by tier: the fallback figure is the evidence
        // that POR variables are reachable at all. If it stays zero while POR
        // clauses exist, either nothing was classified or the search never ran
        // out of ordinary candidates.
        log.statistics() << "decisions: " << solver->decisions << " total, "
                         << solver->stats_por_fallback_decisions
                         << " from the POR fallback tier, "
                         << solver->stats_por_decisions
                         << " landing on a POR variable; conflicts: "
                         << solver->conflicts << ", propagations: "
                         << solver->propagations
                         << "; CS-first: "
                         << (solver->cs_first_enabled ? "on" : "off")
                         << messaget::eom;
        if(getenv("LAZYPO_PROBE_CLASSES") != nullptr)
          log.statistics()
            << "probe classes (other/clock/rf): decisions "
            << solver->stats_probe_dec[0] << "/" << solver->stats_probe_dec[1]
            << "/" << solver->stats_probe_dec[2] << "; learnt literals "
            << solver->stats_probe_lits[0] << "/" << solver->stats_probe_lits[1]
            << "/" << solver->stats_probe_lits[2] << "; learnt clauses with "
            << solver->stats_probe_learnts[0] << "/"
            << solver->stats_probe_learnts[1] << "/"
            << solver->stats_probe_learnts[2] << "; conflicts using POR clauses "
            << solver->stats_conflicts_with_por << " of " << solver->conflicts
            << ", POR clauses used " << solver->stats_por_reasons
            << "; learnt shared/local: made " << solver->stats_learnt_made[1] << "/"
            << solver->stats_learnt_made[0] << ", uses " << solver->stats_learnt_uses[1]
            << "/" << solver->stats_learnt_uses[0] << ", deleted "
            << solver->stats_learnt_removed[1] << "/" << solver->stats_learnt_removed[0]
            << "; shared-value decisions " << solver->stats_probe_dec[3] << messaget::eom;
        if(getenv("LAZYPO_THREAD_SPLIT") != nullptr)
          log.statistics() << "thread split: learnt clauses local-to-one-thread "
                           << solver->stats_split[0] << ", interface-only "
                           << solver->stats_split[1] << ", mixed " << solver->stats_split[2]
                           << "; pair view: thread-local " << solver->stats_pair[0]
                           << ", pair-local " << solver->stats_pair[1] << ", global "
                           << solver->stats_pair[2]
                           << "; ring view (" << solver->rr_threads << " threads): no slot " << solver->stats_rr[0]
                           << ", one slot " << solver->stats_rr[1] << ", two adjacent " << solver->stats_rr[2]
                           << ", window 3 " << solver->stats_rr[3] << ", window <= threads " << solver->stats_rr[4]
                           << ", wider " << solver->stats_rr[5]
                           << "; ring by thread: none " << solver->stats_ring[0] << ", one thread " << solver->stats_ring[1]
                           << ", two adjacent threads " << solver->stats_ring[2] << ", three consecutive " << solver->stats_ring[3]
                           << ", other " << solver->stats_ring[4]
                           << "; input clauses by thread: none " << solver->stats_ring_orig[0] << ", one thread " << solver->stats_ring_orig[1]
                           << ", two adjacent " << solver->stats_ring_orig[2] << ", three consecutive " << solver->stats_ring_orig[3]
                           << ", other " << solver->stats_ring_orig[4]
                           << "; global by thread set" << [&] {
                                std::vector<std::pair<uint64_t, uint64_t>> v(
                                  solver->global_masks.begin(), solver->global_masks.end());
                                std::sort(v.begin(), v.end(), [](auto &x, auto &y) { return x.second > y.second; });
                                std::string r;
                                for(std::size_t i = 0; i < v.size() && i < 6; ++i) {
                                  r += " {";
                                  bool first = true;
                                  for(int t = 0; t < 63; ++t)
                                    if(v[i].first >> t & 1) { r += (first ? "" : ",") + std::string("T") + std::to_string(t); first = false; }
                                  if(v[i].first >> 63) r += first ? "X" : ",X";
                                  r += "}=" + std::to_string(v[i].second);
                                }
                                return r;
                              }()
                           << " (of " << solver->conflicts << " conflicts)" << messaget::eom;

        if(sat_result)
        {
          log.status() << "SAT checker: instance is SATISFIABLE"
                       << messaget::eom;
          status = statust::SAT;
          return resultt::P_SATISFIABLE;
        }
        else
        {
          log.status() << "SAT checker: instance is UNSATISFIABLE"
                       << messaget::eom;
        }
      }
    }

    status = statust::UNSAT;
    return resultt::P_UNSATISFIABLE;
  }
  catch(Glucose::OutOfMemoryException)
  {
    log.error() << "SAT checker ran out of memory" << messaget::eom;
    status = statust::ERROR;
    throw std::bad_alloc();
  }
}

template<typename T>
void satcheck_glucose_baset<T>::set_assignment(literalt a, bool value)
{
  PRECONDITION(!a.is_constant());

  try
  {
    unsigned v = a.var_no();
    bool sign = a.sign();

    // MiniSat2 kills the model in case of UNSAT
    solver->model.growTo(v + 1);
    value ^= sign;
    solver->model[v] = Glucose::lbool(value);
  }
  catch(Glucose::OutOfMemoryException)
  {
    log.error() << "SAT checker ran out of memory" << messaget::eom;
    status = statust::ERROR;
    throw std::bad_alloc();
  }
}

template <typename T>
satcheck_glucose_baset<T>::satcheck_glucose_baset(
  message_handlert &message_handler)
  : cnf_solvert(message_handler), solver(util_make_unique<T>())
{
  // Seeded randomness inside the solver, for measuring how its run time
  // depends on its own choices (all off unless set): LAZYPO_SOLVER_SEED (the
  // seed, a positive number), LAZYPO_RND_INIT (random initial activities),
  // LAZYPO_RND_FREQ (share of random decisions), LAZYPO_RND_POL (random
  // polarity), LAZYPO_NEAR_TIE (random choice among near-best candidates).
  if(const char *s = getenv("LAZYPO_SOLVER_SEED"))
    solver->random_seed = std::stod(s);
  if(getenv("LAZYPO_RND_INIT") != nullptr)
    solver->rnd_init_act = true;
  if(const char *s = getenv("LAZYPO_RND_FREQ"))
    solver->random_var_freq = std::stod(s);
  if(getenv("LAZYPO_RND_POL") != nullptr)
    solver->rnd_pol = true;
  if(const char *s = getenv("LAZYPO_NEAR_TIE"))
    solver->near_tie_eps = std::stod(s);
}

template <typename T>
satcheck_glucose_baset<T>::~satcheck_glucose_baset() = default;

template<typename T>
bool satcheck_glucose_baset<T>::is_in_conflict(literalt a) const
{
  int v=a.var_no();

  for(int i=0; i<solver->conflict.size(); i++)
    if(var(solver->conflict[i])==v)
      return true;

  return false;
}

template<typename T>
void satcheck_glucose_baset<T>::set_assumptions(const bvt &bv)
{
  assumptions=bv;

  for(const auto &literal : assumptions)
  {
    INVARIANT(
      !literal.is_constant(), "assumption literals must not be constant");
  }
}

template class satcheck_glucose_baset<Glucose::Solver>;
template class satcheck_glucose_baset<Glucose::SimpSolver>;

void satcheck_glucose_simplifiert::set_frozen(literalt a)
{
  try
  {
    if(!a.is_constant())
    {
      add_variables();
      solver->setFrozen(a.var_no(), true);
    }
  }
  catch(Glucose::OutOfMemoryException)
  {
    log.error() << "SAT checker ran out of memory" << messaget::eom;
    status = statust::ERROR;
    throw std::bad_alloc();
  }
}

bool satcheck_glucose_simplifiert::is_eliminated(literalt a) const
{
  PRECONDITION(!a.is_constant());

  return solver->isEliminated(a.var_no());
}
