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
#include <util/simplify_expr.h>
#include <util/std_code.h>
#include <util/std_expr.h>
#include <util/symbol.h>

#include <goto-programs/goto_model.h>

#include "thread_spawn_loops.h"

#include <map>
#include <set>
#include <vector>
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
  race_cutofft(goto_modelt &m, message_handlert &mh, bool assertions)
    : model(m), ns(m.symbol_table), log(mh), assertions(assertions)
  {
  }

  bool run();

private:
  goto_modelt &model;
  namespacet ns;
  messaget log;
  bool assertions;                     // --assert-cutoff
  std::set<irep_idt> assert_functions; // their branch stays exact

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
  bool counter_check();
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
    if(assert_functions.count(f) != 0)
      continue; // the check itself: exact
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

/// --assert-cutoff: the assertions are checks "counter x = 0" of counters
/// with the counter discipline (paper-update/lean/RaceCutoff.lean,
/// counter_cutoff): then a violation with any number of threads is a
/// violation of the checking thread, one more thread, and their creators.
///
///   - every assertion is reach_error's assert(0); reach_error is called only
///     by assertion functions, whose body is "if(!p) { reach_error();
///     abort(); }" for their parameter p; they are called only at check
///     sites, with argument x == 0 for a counter x;
///   - a counter is a global, zero at start, written only by x = x + 1 and
///     x = x - 1 and read only there and at its check sites;
///   - one mutex is held at every access of x (so an increment, a decrement
///     and a check are single actions, as in the theorem);
///   - in every function, the net contribution to x (increments minus
///     decrements since the function began) is 0 or 1 at every point, the
///     same on every path to a point, 0 at the end and at every check site,
///     and 0 at every call of a function that touches a counter.
bool race_cutofft::counter_check()
{
  const auto &fm = model.goto_functions.function_map;
  const irep_idt reach_error = "reach_error";

  auto strip = [](const exprt &e) -> const exprt & {
    const exprt *r = &e;
    while(r->id() == ID_typecast)
      r = &to_typecast_expr(*r).op();
    return *r;
  };

  // assertion functions
  auto is_assert_fn = [&](const irep_idt &f) {
    const auto &fn = fm.at(f);
    if(fn.parameter_identifiers.size() != 1)
      return false;
    const irep_idt &p = fn.parameter_identifiers.front();
    std::vector<const goto_programt::instructiont *> code;
    for(const auto &i : fn.body.instructions)
      if(!i.is_skip() && !i.is_location() && !i.is_end_function())
        code.push_back(&i);
    if(code.size() != 3 || !code[0]->is_goto() || !code[1]->is_function_call() ||
       !code[2]->is_function_call())
      return false;
    const exprt &c = code[0]->condition();
    if(c.id() != ID_notequal || strip(to_binary_expr(c).op0()).id() != ID_symbol ||
       to_symbol_expr(strip(to_binary_expr(c).op0())).get_identifier() != p ||
       !strip(to_binary_expr(c).op1()).is_zero())
      return false;
    return callee(*code[1]) == reach_error && callee(*code[2]) == "abort" &&
           code[0]->get_target()->is_end_function();
  };

  for(const auto &f : functions)
    for(const auto &i : fm.at(f).body.instructions)
    {
      if(
        i.is_assert() &&
        (f != reach_error || !simplify_expr(i.condition(), ns).is_false()))
        return give_up("an assertion other than reach_error's, in " +
                       id2string(f));
      if(i.is_function_call() && callee(i) == reach_error)
      {
        if(!is_assert_fn(f))
          return give_up("reach_error called outside an assertion function, in " +
                         id2string(f));
        assert_functions.insert(f);
      }
    }
  if(assert_functions.empty())
    return give_up("no assertion");

  // check sites and counters
  std::map<irep_idt, std::set<std::string>> locks_of; // counter -> lockset
  std::set<irep_idt> counters;
  auto counter_of_check = [&](const goto_programt::instructiont &i) -> irep_idt {
    if(!i.is_function_call() || assert_functions.count(callee(i)) == 0 ||
       i.call_arguments().size() != 1)
      return irep_idt();
    const exprt &a = strip(i.call_arguments().front());
    if(a.id() != ID_equal)
      return irep_idt();
    const exprt &l = strip(to_equal_expr(a).lhs()), &r = strip(to_equal_expr(a).rhs());
    const exprt &x = r.is_zero() ? l : r;
    if(!(l.is_zero() || r.is_zero()) || x.id() != ID_symbol ||
       !is_static(to_symbol_expr(x).get_identifier()))
      return irep_idt();
    return to_symbol_expr(x).get_identifier();
  };
  for(const auto &f : functions)
    for(const auto &i : fm.at(f).body.instructions)
      if(i.is_function_call() && assert_functions.count(callee(i)) != 0)
      {
        const irep_idt x = counter_of_check(i);
        if(x.empty())
          return give_up("an assertion that is not counter = 0, in " +
                         id2string(f));
        counters.insert(x);
      }

  // x := x + 1 or x := x - 1: +1, -1, or 0 for anything else
  auto step_of = [&](const goto_programt::instructiont &i, const irep_idt &x) {
    if(!i.is_assign() || i.assign_lhs().id() != ID_symbol ||
       to_symbol_expr(i.assign_lhs()).get_identifier() != x)
      return 0;
    const exprt &r = strip(i.assign_rhs());
    if((r.id() != ID_plus && r.id() != ID_minus) || r.operands().size() != 2)
      return 0;
    const exprt &a = strip(r.operands()[0]), &b = strip(r.operands()[1]);
    if(a.id() != ID_symbol || to_symbol_expr(a).get_identifier() != x ||
       !b.is_constant() || !b.is_one())
      return 0;
    return r.id() == ID_plus ? 1 : -1;
  };
  auto mentions = [](const exprt &e, const irep_idt &x) {
    bool m = false;
    e.visit_pre([&](const exprt &y) {
      m |= y.id() == ID_symbol && to_symbol_expr(y).get_identifier() == x;
    });
    return m;
  };
  for(const auto &x : counters)
  {
    const symbolt &s = ns.lookup(x);
    if(s.value.is_not_nil() && !s.value.is_zero())
      return give_up("counter " + id2string(x) + " not zero at start");
    if(address_taken.count(x) != 0)
      return give_up("address of counter " + id2string(x) + " taken");
    for(const auto &f : functions)
      for(const auto &i : fm.at(f).body.instructions)
      {
        if(step_of(i, x) != 0 || counter_of_check(i) == x)
          continue;
        bool m = false;
        if(i.is_assign())
          m = mentions(i.assign_lhs(), x) || mentions(i.assign_rhs(), x);
        else if(i.is_function_call())
        {
          m = mentions(i.call_lhs(), x);
          for(const auto &a : i.call_arguments())
            m |= mentions(a, x);
        }
        else if(i.has_condition())
          m = mentions(i.condition(), x);
        else if(i.is_set_return_value())
          m = mentions(i.return_value(), x);
        if(m)
          return give_up("counter " + id2string(x) + " used otherwise, in " +
                         id2string(f));
      }
  }

  // functions touching a counter, directly or through calls
  std::set<irep_idt> touches;
  for(const auto &f : functions)
    for(const auto &i : fm.at(f).body.instructions)
      for(const auto &x : counters)
        if(step_of(i, x) != 0 || counter_of_check(i) == x)
          touches.insert(f);
  for(bool changed = true; changed;)
  {
    changed = false;
    for(const auto &f : functions)
      if(touches.count(f) == 0)
        for(const auto &i : fm.at(f).body.instructions)
          if(i.is_function_call() && touches.count(callee(i)) != 0)
          {
            changed |= touches.insert(f).second;
            break;
          }
  }

  // per function: net contribution and must-held mutexes
  struct statet
  {
    std::map<irep_idt, int> net;
    std::set<std::string> held;
  };
  auto mutex_of = [&](const goto_programt::instructiont &i) -> std::string {
    if(i.call_arguments().empty())
      return "";
    const exprt &a = strip(i.call_arguments().front());
    if(a.id() != ID_address_of)
      return "";
    const exprt &o = to_address_of_expr(a).object();
    return o.id() == ID_symbol && is_static(to_symbol_expr(o).get_identifier())
             ? id2string(to_symbol_expr(o).get_identifier())
             : "";
  };
  for(const auto &x : counters)
    locks_of[x] = {"*"}; // "*": no access seen yet
  for(const auto &f : functions)
  {
    if(touches.count(f) == 0)
      continue;
    const goto_programt &body = fm.at(f).body;
    std::map<unsigned, statet> at;
    statet entry;
    for(const auto &x : counters)
      entry.net[x] = 0;
    at[body.instructions.begin()->location_number] = entry;
    std::vector<goto_programt::const_targett> work{body.instructions.begin()};
    while(!work.empty())
    {
      const auto it = work.back();
      work.pop_back();
      statet s = at.at(it->location_number);
      const std::string where = it->source_location().as_string();
      if(it->is_function_call())
      {
        const irep_idt g = callee(*it);
        if(g == "pthread_mutex_lock" && !mutex_of(*it).empty())
          s.held.insert(mutex_of(*it));
        else if(g == "pthread_mutex_unlock")
          s.held.erase(mutex_of(*it));
        const irep_idt x = counter_of_check(*it);
        if(!x.empty())
        {
          if(s.net[x] != 0)
            return give_up("check of " + id2string(x) +
                           " inside the checker's own access, " + where);
        }
        else if(touches.count(g) != 0)
          for(const auto &n : s.net)
            if(n.second != 0)
              return give_up("call of " + id2string(g) +
                             " inside an access of " + id2string(n.first) +
                             ", " + where);
      }
      for(const auto &x : counters)
      {
        const int d = step_of(*it, x);
        if(d == 0)
          continue;
        const int n = s.net[x] + d;
        if(n != 0 && n != 1)
          return give_up("counter discipline broken for " + id2string(x) +
                         ", " + where);
        s.net[x] = n;
      }
      if(it->is_end_function())
      {
        for(const auto &n : s.net)
          if(n.second != 0)
            return give_up("function " + id2string(f) + " ends inside an access of " +
                           id2string(n.first));
        continue;
      }
      std::vector<goto_programt::const_targett> succ;
      if(it->is_goto())
      {
        // a jump never taken (the do { } while(0) of a macro) is no path
        const exprt c = simplify_expr(it->condition(), ns);
        if(!c.is_false())
          succ.push_back(it->get_target());
        if(!c.is_true())
          succ.push_back(std::next(it));
      }
      else if(!(it->is_function_call() &&
                (callee(*it) == "abort" || callee(*it) == "exit")))
        succ.push_back(std::next(it));
      for(const auto &n : succ)
      {
        auto old = at.find(n->location_number);
        if(old == at.end())
        {
          at[n->location_number] = s;
          work.push_back(n);
          continue;
        }
        if(old->second.net != s.net)
          return give_up("paths disagree on a counter in " + id2string(f) +
                         ", " + n->source_location().as_string());
        std::set<std::string> meet;
        for(const auto &l : old->second.held)
          if(s.held.count(l))
            meet.insert(l);
        if(meet != old->second.held)
        {
          old->second.held = meet;
          work.push_back(n);
        }
      }
    }
    // the mutexes held at every access, from the fixpoint (state before
    // each instruction)
    for(auto it = body.instructions.begin(); it != body.instructions.end(); ++it)
    {
      const auto st = at.find(it->location_number);
      if(st == at.end())
        continue; // unreachable
      for(const auto &x : counters)
      {
        if(step_of(*it, x) == 0 && counter_of_check(*it) != x)
          continue;
        auto &ls = locks_of[x];
        if(ls.count("*"))
          ls = st->second.held;
        else
          for(auto l = ls.begin(); l != ls.end();)
            l = st->second.held.count(*l) ? std::next(l) : ls.erase(l);
      }
    }
  }
  for(const auto &x : counters)
    if(locks_of[x].empty() || locks_of[x].count("*"))
      return give_up("no mutex common to every access of " + id2string(x));
  return true;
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
  if(assertions && !counter_check())
  {
    log.status() << "Assertion cutoff: not applicable (" << why << ")"
                 << messaget::eom;
    return false;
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
  log.status() << (assertions ? "Assertion" : "Race") << " cutoff: applies; " << n
               << " branch(es) on shared data made nondeterministic"
               << messaget::eom;
  return true;
}
} // namespace

bool race_cutoff(
  goto_modelt &goto_model,
  message_handlert &message_handler,
  bool assertions)
{
  return race_cutofft(goto_model, message_handler, assertions).run();
}
