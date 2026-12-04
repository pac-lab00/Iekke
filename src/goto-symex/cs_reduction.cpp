/*******************************************************************\

Module: Shared accesses that commute with every other thread

\*******************************************************************/

/// \file
/// --cs-reduction, see cs_reduction.h

#include "cs_reduction.h"

#include <util/std_expr.h>

#include <map>

namespace
{
/// a => b when every conjunct of b is a conjunct of a, after unfolding the
/// guard symbols that --summarise-guards defines by GUARD assignments (a
/// callee's exit guard g is written g0 && b with b defined as g). Syntactic,
/// so sound: it may only miss implications.
bool guard_implies(
  const exprt &a,
  const exprt &b,
  const std::map<exprt, exprt> &definitions)
{
  if(b.is_true() || a == b)
    return true;
  std::set<exprt> conjuncts;
  const auto add = [&](const exprt &e, const auto &self) -> void {
    if(e.id() == ID_and)
    {
      for(const auto &op : e.operands())
        self(op, self);
      return;
    }
    if(!conjuncts.insert(e).second)
      return;
    const auto d = definitions.find(e);
    if(d != definitions.end())
      self(d->second, self);
  };
  add(a, add);
  bool all = true;
  const auto check = [&](const exprt &e, const auto &self) -> void {
    if(e.id() == ID_and)
      for(const auto &op : e.operands())
        self(op, self);
    else if(!e.is_true() && !conjuncts.count(e))
      all = false;
  };
  check(b, check);
  return all;
}

bool is_mutex_function(const irep_idt &f)
{
  return f == "pthread_mutex_lock" || f == "pthread_mutex_unlock";
}
} // namespace

symex_target_equationt::SSA_stepst::const_iterator
cs_reductiont::prologue_end(const symex_target_equationt::SSA_stepst &steps)
{
  auto spawn = steps.begin();
  while(spawn != steps.end() && !spawn->is_spawn())
    ++spawn;
  if(spawn == steps.end())
    return steps.end();
  for(auto it = spawn; it != steps.begin();)
  {
    --it;
    if(it->is_shared_write() || it->is_shared_read())
      return it;
  }
  return steps.end();
}

bool cs_reductiont::other_than(
  const std::unordered_map<irep_idt, threadst> &m,
  const irep_idt &id,
  std::size_t t)
{
  const auto f = m.find(id);
  if(f == m.end())
    return false;
  for(const auto u : f->second)
    if(u != t)
      return true;
  return false;
}

cs_reductiont::cs_reductiont(
  const symex_target_equationt::SSA_stepst &steps,
  unsigned mode,
  symex_target_equationt::SSA_stepst::const_iterator prologue_end)
  : mode(mode)
{
  if(mode == 0)
    return;

  // Who reads and who writes each object, outside thread 0's prologue.
  {
    bool in_prologue = prologue_end != steps.end();
    for(auto it = steps.begin(); it != steps.end(); ++it)
    {
      if(in_prologue && it == prologue_end)
        in_prologue = false;
      if(!(it->is_shared_write() || it->is_shared_read()))
        continue;
      if(!can_cast_expr<symbol_exprt>(it->ssa_lhs))
        continue;
      if(in_prologue && it->source.thread_nr == 0)
        continue;
      (it->is_shared_write() ? writers : readers)
        [it->ssa_lhs.get_l1_object_identifier()]
          .insert(it->source.thread_nr);
    }
  }

  if(mode < 2)
    return;

  // Lock-protected objects (Lipton movers). A lock is an object written both
  // in pthread_mutex_lock and in pthread_mutex_unlock. It is held after a
  // write in pthread_mutex_lock, for an access whose guard implies that
  // write's; any other write to it (unlock, cond_wait, ...) releases it. The
  // mutex shadow array and symbolically indexed mutexes are never locks here.
  std::unordered_set<irep_idt> locks;
  {
    std::unordered_set<irep_idt> in_lock, in_unlock;
    for(const auto &st : steps)
    {
      if(!st.is_shared_write() || !can_cast_expr<symbol_exprt>(st.ssa_lhs))
        continue;
      const auto id = st.ssa_lhs.get_l1_object_identifier();
      if(st.source.function_id == "pthread_mutex_lock")
        in_lock.insert(id);
      else if(st.source.function_id == "pthread_mutex_unlock")
        in_unlock.insert(id);
    }
    for(const auto &k : in_lock)
      if(in_unlock.count(k))
        locks.insert(k);
  }

  std::map<exprt, exprt> guard_definitions;
  for(const auto &st : steps)
    if(
      st.is_assignment() &&
      st.assignment_type == symex_targett::assignment_typet::GUARD)
    {
      guard_definitions.emplace(st.ssa_lhs, st.ssa_rhs);
    }

  std::unordered_set<irep_idt> unprotected;
  std::map<std::size_t, std::map<irep_idt, exprt>> held;
  bool in_prologue = prologue_end != steps.end();
  for(auto it = steps.begin(); it != steps.end(); ++it)
  {
    if(in_prologue && it == prologue_end)
      in_prologue = false;
    if(!(it->is_shared_write() || it->is_shared_read()))
      continue;
    if(!can_cast_expr<symbol_exprt>(it->ssa_lhs))
      continue;
    const std::size_t t = it->source.thread_nr;
    const auto id = it->ssa_lhs.get_l1_object_identifier();
    if(locks.count(id))
    {
      if(it->is_shared_write())
      {
        if(it->source.function_id == "pthread_mutex_lock")
          held[t][id] = it->guard;
        else
          held[t].erase(id);
      }
      continue;
    }
    if(is_mutex_function(it->source.function_id))
      continue;
    if(in_prologue && t == 0)
      continue;
    if(unprotected.count(id))
      continue;
    std::set<irep_idt> holding;
    for(const auto &h : held[t])
      if(guard_implies(it->guard, h.second, guard_definitions))
        holding.insert(h.first);
    const auto f = protected_by.find(id);
    if(f == protected_by.end())
      protected_by.emplace(id, holding);
    else
    {
      std::set<irep_idt> both;
      for(const auto &k : f->second)
        if(holding.count(k))
          both.insert(k);
      f->second.swap(both);
    }
    if(protected_by[id].empty())
    {
      protected_by.erase(id);
      unprotected.insert(id);
    }
  }
}

bool cs_reductiont::commutes(const SSA_stept &step) const
{
  if(mode == 0)
    return false;
  const auto id = step.ssa_lhs.get_l1_object_identifier();
  const std::size_t t = step.source.thread_nr;
  if(
    mode >= 2 && protected_by.count(id) &&
    !is_mutex_function(step.source.function_id))
  {
    return true;
  }
  if(other_than(writers, id, t))
    return false;
  if(step.is_shared_write() && other_than(readers, id, t))
    return false;
  return true;
}
