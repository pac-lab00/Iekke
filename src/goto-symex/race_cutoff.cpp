/*******************************************************************\

Module: Race cutoff

\*******************************************************************/

/// \file
/// A data race is two threads both about to access the same location, one of
/// them writing. When no thread's control flow and no address it accesses
/// depend on shared data, each thread runs one of a fixed set of action
/// sequences (locks, reads, writes, thread start and join), chosen by its own
/// nondeterminism only. Dropping threads from an execution then leaves an
/// execution of the remaining threads -- locks are only freer, a join of a
/// dropped thread no longer waits -- with the remaining threads at the same
/// positions (proved in paper-update/lean/RaceCutoff.lean, race_cutoff). So a
/// race between two threads of a family of identical threads is a race of the
/// program in which main creates two threads of that family: verifying that
/// program race-free proves the original race-free for every family size.
///
/// The pass establishes the condition and makes it true:
///
///   - shared data: a global written outside the static initialisation, a
///     local whose address is taken, anything read through a pointer, and the
///     result of a call to a function without a body;
///   - tainted: such a value, and every local, parameter or return value it
///     flows into;
///   - addresses must not be tainted: a dereference of a tainted pointer, or
///     an index of a tainted value into anything but a plain local array,
///     makes the pass give up;
///   - branches may be: a branch on tainted data becomes a nondeterministic
///     branch, an assumption on tainted data is dropped. That only adds
///     executions, so a race-free answer still holds for the original; the
///     condition is first copied into a fresh local so that its reads, and
///     the races on them, stay;
///   - families: threads are created by main only, in the loops
///     thread_spawn_loops.h recognises or one at a time; every thread of a
///     loop runs the same function with the same constant argument and never
///     asks for its own identity (pthread_self), so its instances are
///     interchangeable; no thread creates threads;
///   - synchronisation: mutexes and join only. Condition variables, barriers,
///     semaphores and any other primitive are not freer when threads are
///     dropped, and make the pass give up.
///
/// The library's own models (pthread_*, __CPROVER_*) are left exact: they
/// are the lock, start and join actions of the argument.

#include "race_cutoff.h"

#include <util/c_types.h>
#include <util/fresh_symbol.h>
#include <util/message.h>
#include <util/pointer_expr.h>
#include <util/std_code.h>
#include <util/std_expr.h>
#include <util/symbol.h>

#include <goto-programs/goto_model.h>

#include "thread_spawn_loops.h"

#include <map>
#include <set>
#include <string>

namespace
{
bool starts_with(const irep_idt &id, const char *prefix)
{
  return id2string(id).rfind(prefix, 0) == 0;
}

/// library functions that are synchronisation actions of the argument
bool is_sync_model(const irep_idt &f)
{
  static const std::set<std::string> allowed = {
    "pthread_mutex_lock",       "pthread_mutex_unlock",
    "pthread_mutex_trylock",    "pthread_mutex_init",
    "pthread_mutex_destroy",    "pthread_mutexattr_init",
    "pthread_mutexattr_settype", "pthread_mutexattr_destroy",
    "pthread_create",           "pthread_join",
    "pthread_exit",             "pthread_attr_init",
    "pthread_attr_destroy"};
  return allowed.count(id2string(f)) != 0;
}

/// not followed and not refused: their bodies are internal to the model
bool is_internal(const irep_idt &f)
{
  return starts_with(f, "__CPROVER_") || starts_with(f, "__spawned_thread") ||
         is_sync_model(f);
}

class race_cutofft
{
public:
  race_cutofft(goto_modelt &m, message_handlert &mh)
    : model(m), ns(m.symbol_table), log(mh)
  {
  }

  bool run();

private:
  goto_modelt &model;
  namespacet ns;
  messaget log;

  std::set<irep_idt> functions;        // user code reachable from main
  std::set<irep_idt> written_globals;  // static lifetime, written after init
  std::set<irep_idt> address_taken;    // locals whose address is taken
  std::set<irep_idt> tainted;          // locals and parameters
  std::set<irep_idt> tainted_return;   // functions
  bool any_pointer_write = false;
  std::string why;                     // the reason the pass gave up

  bool give_up(const std::string &reason)
  {
    if(why.empty())
      why = reason;
    return false;
  }

  bool has_body(const irep_idt &f) const
  {
    const auto it = model.goto_functions.function_map.find(f);
    return it != model.goto_functions.function_map.end() &&
           it->second.body_available();
  }

  static irep_idt callee(const goto_programt::instructiont &i)
  {
    const exprt &f = i.call_function();
    return f.id() == ID_symbol ? to_symbol_expr(f).get_identifier()
                               : irep_idt();
  }

  bool is_static(const irep_idt &id) const
  {
    const symbolt *s;
    return !ns.lookup(id, s) && s->is_static_lifetime;
  }

  bool is_plain_local(const exprt &e) const
  {
    return e.id() == ID_symbol &&
           !is_static(to_symbol_expr(e).get_identifier()) &&
           address_taken.count(to_symbol_expr(e).get_identifier()) == 0;
  }

  static const exprt &root(const exprt &e)
  {
    const exprt *r = &e;
    while(r->id() == ID_member || r->id() == ID_index ||
          r->id() == ID_typecast)
      r = &r->operands()[0];
    return *r;
  }

  bool collect();
  bool value_tainted(const exprt &e) const;
  bool address_tainted(const exprt &e) const;
  bool addresses_fixed(const exprt &e) const;
  void propagate();
  std::size_t transform();
};

/// user functions reachable from main and from thread entries; the families
bool race_cutofft::collect()
{
  const irep_idt entry = "main";
  if(!has_body(entry))
    return give_up("no main");
  std::set<irep_idt> todo{entry};
  std::set<irep_idt> thread_entries;
  while(!todo.empty())
  {
    const irep_idt f = *todo.begin();
    todo.erase(todo.begin());
    if(!functions.insert(f).second)
      continue;
    for(const auto &i : model.goto_functions.function_map.at(f).body.instructions)
    {
      if(!i.is_function_call())
        continue;
      const irep_idt g = callee(i);
      if(g.empty())
        return give_up("call through a function pointer in " + id2string(f));
      if(g == "pthread_create")
      {
        if(f != entry)
          return give_up("thread created outside main, in " + id2string(f));
        const auto &args = i.call_arguments();
        if(args.size() != 4)
          return give_up("pthread_create with " + std::to_string(args.size()) +
                         " arguments");
        exprt start = args[2];
        while(start.id() == ID_typecast)
          start = to_typecast_expr(start).op();
        if(start.id() == ID_address_of)
          start = to_address_of_expr(start).object();
        if(start.id() != ID_symbol)
          return give_up("thread start routine not a named function");
        exprt arg = args[3];
        while(arg.id() == ID_typecast)
          arg = to_typecast_expr(arg).op();
        if(!arg.is_constant())
          return give_up("thread argument not a constant");
        const irep_idt t = to_symbol_expr(start).get_identifier();
        thread_entries.insert(t);
        todo.insert(t);
        continue;
      }
      if(g == "pthread_self")
        return give_up("pthread_self: threads of a family not interchangeable");
      if(starts_with(g, "pthread_") || starts_with(g, "sem_"))
      {
        if(!is_sync_model(g))
          return give_up("synchronisation not covered: " + id2string(g));
        continue;
      }
      if(is_internal(g) || starts_with(g, "__VERIFIER_nondet_"))
        continue;
      if(!has_body(g))
      {
        for(const auto &a : i.call_arguments())
          if(a.type().id() == ID_pointer)
            return give_up("body-less function taking a pointer: " +
                           id2string(g));
        continue;
      }
      todo.insert(g);
    }
  }
  for(const auto &t : thread_entries)
    if(t == entry)
      return give_up("main started as a thread");

  // writes and address-taken locals over the whole reachable code, the
  // library models included (a mutex is written by its model)
  std::set<irep_idt> all = functions;
  for(const auto &f : model.goto_functions.function_map)
    if(is_sync_model(f.first))
      all.insert(f.first);
  for(const auto &f : all)
  {
    if(!has_body(f))
      continue;
    for(const auto &i : model.goto_functions.function_map.at(f).body.instructions)
    {
      auto note = [&](const exprt &e) {
        e.visit_pre([&](const exprt &x) {
          if(x.id() == ID_address_of)
          {
            const exprt &r = root(to_address_of_expr(x).object());
            if(r.id() == ID_symbol && !is_static(to_symbol_expr(r).get_identifier()))
              address_taken.insert(to_symbol_expr(r).get_identifier());
          }
        });
      };
      if(i.is_assign())
      {
        const exprt &r = root(i.assign_lhs());
        if(r.id() == ID_symbol)
        {
          if(is_static(to_symbol_expr(r).get_identifier()))
            written_globals.insert(to_symbol_expr(r).get_identifier());
        }
        else
          any_pointer_write = true;
        note(i.assign_lhs());
        note(i.assign_rhs());
      }
      else if(i.is_function_call())
      {
        if(i.call_lhs().is_not_nil())
        {
          const exprt &r = root(i.call_lhs());
          if(r.id() == ID_symbol)
          {
            if(is_static(to_symbol_expr(r).get_identifier()))
              written_globals.insert(to_symbol_expr(r).get_identifier());
          }
          else
            any_pointer_write = true;
        }
        for(const auto &a : i.call_arguments())
          note(a);
      }
      else if(i.has_condition())
        note(i.condition());
    }
  }
  return true;
}

/// may the value of e depend on shared data?
bool race_cutofft::value_tainted(const exprt &e) const
{
  if(e.id() == ID_symbol)
  {
    const irep_idt &id = to_symbol_expr(e).get_identifier();
    if(e.type().id() == ID_code)
      return false;
    if(is_static(id))
      return written_globals.count(id) != 0 ||
             (any_pointer_write && !starts_with(id, "__CPROVER_"));
    return tainted.count(id) != 0 || address_taken.count(id) != 0;
  }
  if(e.id() == ID_dereference)
    return true;
  if(e.id() == ID_address_of)
    return address_tainted(to_address_of_expr(e).object());
  if(e.id() == ID_side_effect && to_side_effect_expr(e).get_statement() == ID_nondet)
    return false;
  for(const auto &op : e.operands())
    if(value_tainted(op))
      return true;
  return false;
}

/// may the address of the object e depend on shared data?
bool race_cutofft::address_tainted(const exprt &e) const
{
  if(e.id() == ID_symbol)
    return false;
  if(e.id() == ID_dereference)
    return value_tainted(to_dereference_expr(e).pointer());
  if(e.id() == ID_index)
    return address_tainted(to_index_expr(e).array()) ||
           value_tainted(to_index_expr(e).index());
  if(e.id() == ID_member)
    return address_tainted(to_member_expr(e).compound());
  if(e.id() == ID_typecast)
    return address_tainted(to_typecast_expr(e).op());
  return value_tainted(e);
}

/// no access in e at an address that depends on shared data
bool race_cutofft::addresses_fixed(const exprt &e) const
{
  bool ok = true;
  e.visit_pre([&](const exprt &x) {
    if(!ok)
      return;
    if(x.id() == ID_dereference && value_tainted(to_dereference_expr(x).pointer()))
      ok = false;
    else if(
      x.id() == ID_index && value_tainted(to_index_expr(x).index()) &&
      !is_plain_local(root(x)))
      ok = false;
  });
  return ok;
}

void race_cutofft::propagate()
{
  bool changed = true;
  while(changed)
  {
    changed = false;
    auto mark = [&](const exprt &lhs) {
      const exprt &r = root(lhs);
      if(r.id() == ID_symbol && !is_static(to_symbol_expr(r).get_identifier()))
        changed |= tainted.insert(to_symbol_expr(r).get_identifier()).second;
    };
    for(const auto &f : functions)
    {
      for(const auto &i : model.goto_functions.function_map.at(f).body.instructions)
      {
        if(i.is_assign())
        {
          if(value_tainted(i.assign_rhs()))
            mark(i.assign_lhs());
        }
        else if(i.is_set_return_value())
        {
          if(value_tainted(i.return_value()))
            changed |= tainted_return.insert(f).second;
        }
        else if(i.is_function_call())
        {
          const irep_idt g = callee(i);
          const bool user = functions.count(g) != 0;
          if(i.call_lhs().is_not_nil())
          {
            const bool fresh =
              starts_with(g, "__VERIFIER_nondet_") || g == "malloc" ||
              g == "calloc";
            if(user ? tainted_return.count(g) != 0 : !fresh)
              mark(i.call_lhs());
          }
          if(user)
          {
            const auto &params =
              model.goto_functions.function_map.at(g).parameter_identifiers;
            const auto &args = i.call_arguments();
            for(std::size_t k = 0; k < params.size() && k < args.size(); ++k)
              if(value_tainted(args[k]))
                changed |= tainted.insert(params[k]).second;
          }
        }
      }
    }
  }
}

std::size_t race_cutofft::transform()
{
  std::size_t n = 0;
  for(const auto &f : functions)
  {
    goto_programt &body = model.goto_functions.function_map.at(f).body;
    for(auto it = body.instructions.begin(); it != body.instructions.end(); ++it)
    {
      if(!(it->is_goto() || it->is_assume()) || it->condition().is_true() ||
         !value_tainted(it->condition()))
        continue;
      const source_locationt loc = it->source_location();
      symbolt &s = get_fresh_aux_symbol(
        it->condition().type(), id2string(f), "cutoff_cond", loc, ID_C,
        model.symbol_table);
      s.is_static_lifetime = false;
      goto_programt reads;
      reads.add(goto_programt::make_decl(s.symbol_expr(), loc));
      reads.add(goto_programt::make_assignment(s.symbol_expr(), it->condition(), loc));
      if(it->is_goto())
        it->condition_nonconst() = side_effect_expr_nondett(bool_typet(), loc);
      else
        it->turn_into_skip();
      body.insert_before_swap(it, reads);
      ++it;
      ++it; // to the original instruction
      ++n;
    }
    body.update();
  }
  return n;
}

bool race_cutofft::run()
{
  if(!collect())
  {
    log.status() << "Race cutoff: not applicable (" << why << ")"
                 << messaget::eom;
    return false;
  }
  if(compute_thread_management_loops(model.goto_functions, ns).empty())
  {
    log.status() << "Race cutoff: not applicable (no thread family)"
                 << messaget::eom;
    return false;
  }
  propagate();
  for(const auto &f : functions)
    for(const auto &i : model.goto_functions.function_map.at(f).body.instructions)
    {
      bool ok = true;
      if(i.is_assign())
        ok = addresses_fixed(i.assign_lhs()) && addresses_fixed(i.assign_rhs());
      else if(i.is_function_call())
      {
        ok = i.call_lhs().is_nil() || addresses_fixed(i.call_lhs());
        for(const auto &a : i.call_arguments())
          ok = ok && addresses_fixed(a);
      }
      else if(i.has_condition())
        ok = addresses_fixed(i.condition());
      else if(i.is_set_return_value())
        ok = addresses_fixed(i.return_value());
      if(!ok)
      {
        log.status() << "Race cutoff: not applicable (address depends on shared"
                     << " data, " << i.source_location().as_string() << ")"
                     << messaget::eom;
        return false;
      }
    }
  const std::size_t n = transform();
  // tells the checker (multi_path_symex_only_checker.cpp) that two threads
  // per family decide the property: the family loops are cut at two, and the
  // cut is not an under-approximation
  symbolt mark;
  mark.name = RACE_CUTOFF_MARK;
  mark.base_name = RACE_CUTOFF_MARK;
  mark.type = bool_typet();
  mark.mode = ID_C;
  model.symbol_table.insert(std::move(mark));
  log.status() << "Race cutoff: applies; " << n
               << " branch(es) on shared data made nondeterministic"
               << messaget::eom;
  return true;
}
} // namespace

bool race_cutoff(goto_modelt &goto_model, message_handlert &message_handler)
{
  return race_cutofft(goto_model, message_handler).run();
}
