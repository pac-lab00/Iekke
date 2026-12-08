/*******************************************************************\

Module: Violation Witnesses in the YAML Format

\*******************************************************************/

/// \file
/// Violation witnesses in the YAML format of sv-witnesses (version 2.2)
///
/// What a validator needs to replay a concurrent violation, and what this
/// writes:
///  - thread creations: a `function_enter` waypoint on every pthread_create
///    the trace executes (its SPAWN step, which carries the call site), by
///    the creating thread. The k-th of them in the
///    witness names the created thread `thread_id: k` (sv-witnesses,
///    Witness-Format.md, "Thread ID"); symex numbers threads its own way, so
///    the trace's thread numbers are mapped onto that order.
///  - the violation: one `target` waypoint at the statement that violates the
///    property -- for unreach-call the call of reach_error, not the assertion
///    inside it -- or, for a data race, the two racing accesses together in a
///    multi-follow segment, which leaves them unordered as a race is. Both
///    encodings put exactly those two accesses in the trace (under --rounds
///    build_goto_trace reads them from the phase symbols of the model).
/// No assumptions or branchings yet: a validator searches for the interleaving
/// between the waypoints. A witness the validator cannot confirm scores as an
/// unconfirmed answer, which is what a missing witness scores too.

#include "yaml_witness.h"

#include <util/arith_tools.h>
#include <util/namespace.h>
#include <util/optional.h>
#include <util/std_code.h>
#include <util/symbol.h>
#include <util/symbol_table_base.h>
#include <util/source_location.h>

#include "goto_trace.h"

#include <algorithm>

#include <cctype>
#include <cstdlib>
#include <iterator>
#include <fstream>
#include <map>
#include <ostream>
#include <string>
#include <utility>
#include <vector>

namespace
{
struct waypointt
{
  std::string type;
  source_locationt location;
  /// 0 when not known; the column is optional in the format
  std::size_t column;
  /// the line, when it is not the location's (a call over several lines)
  std::size_t line;
  std::size_t thread_id;
  /// a function_return constraint, "\\result == 5"; empty for none
  std::string constraint;
};
} // namespace

static bool usable(const source_locationt &location)
{
  return !location.is_nil() && !location.get_file().empty() &&
         !location.get_line().empty() && !location.is_built_in();
}

static std::string quoted(const std::string &s)
{
  std::string result = "'";
  for(const char c : s)
  {
    if(c == '\'')
      result += "''";
    else
      result += c;
  }
  return result + "'";
}

static std::string base_name(const std::string &path)
{
  const auto slash = path.find_last_of('/');
  return slash == std::string::npos ? path : path.substr(slash + 1);
}

/// The only call of \p callee in the file of \p location, outside its
/// definition: (line, column), both 1-based, the column that of the name.
/// (0, 0) when there is none or more than one.
static std::pair<std::size_t, std::size_t>
only_call_site(const source_locationt &location, const std::string &callee)
{
  const auto path = location.full_path();
  std::ifstream in(path.has_value() ? *path : id2string(location.get_file()));
  std::pair<std::size_t, std::size_t> found{0, 0};
  std::string line;
  for(std::size_t line_nr = 1; std::getline(in, line); ++line_nr)
  {
    for(auto at = line.find(callee); at != std::string::npos;
        at = line.find(callee, at + 1))
    {
      const bool word_start =
        at == 0 || !(std::isalnum(line[at - 1]) || line[at - 1] == '_');
      std::size_t open = at + callee.size();
      while(open < line.size() && (line[open] == ' ' || line[open] == '\t'))
        ++open;
      if(!word_start || open == line.size() || line[open] != '(')
        continue;
      // a definition or declaration: a type before the name
      const auto before = line.find_last_not_of(" \t", at == 0 ? 0 : at - 1);
      if(
        at != 0 && before != std::string::npos &&
        (std::isalnum(line[before]) || line[before] == '_' ||
         line[before] == '*'))
        continue;
      if(found.first != 0)
        return {0, 0};
      found = {line_nr, at + 1};
    }
  }
  return found;
}

/// A call of a __VERIFIER_nondet_* function, which has no body: goto
/// conversion has made it an assignment of a nondet side effect that keeps
/// the function's name.
static bool is_nondet_call_result(const goto_programt::instructiont &instruction)
{
  if(!instruction.is_assign())
    return false;
  const exprt &rhs = instruction.assign_rhs();
  return rhs.id() == ID_side_effect &&
         to_side_effect_expr(rhs).get_statement() == ID_nondet &&
         id2string(rhs.get(ID_C_identifier)).rfind("__VERIFIER_nondet_", 0) == 0;
}

/// Where the value \p step assigned from a __VERIFIER_nondet_* call can be
/// stated as an `assumption` waypoint over the variable, `v == 30`, instead of
/// a `function_return` waypoint over the call, `\\result == 30`:
/// UAutomizer matches no function_return waypoint, so the witness then
/// describes no execution and it rejects it (pthread-overflow/
/// deep-fib-nondet-steps: "Unmatched follow waypoints", TRUE in 0.2 s; the
/// same witness with the assumption is matched and searched).
/// An assumption holds before the statement at its location; it is placed at
/// the next statement of the thread, the trace step \p next, which has to be
/// the fall-through successor of the assignment in the program -- no jump, no
/// call, no end of the variable's scope (a DEAD instruction) in between --
/// so that the variable is in scope there and still has the value.
/// It reads the variable, so it must not race with another thread: only
/// before main creates its first thread, when no other thread exists.
/// \return the variable's name, or nothing when it cannot be used
static optionalt<std::string> assumption_variable(
  const goto_trace_stept &step,
  const goto_trace_stept &next,
  const namespacet &ns)
{
  if(step.full_lhs.id() != ID_symbol || next.thread_nr != step.thread_nr)
    return {};
  if(next.function_id != step.function_id)
    return {};
  const irep_idt &identifier = to_symbol_expr(step.full_lhs).get_identifier();
  const symbolt *symbol;
  // Only a variable with static lifetime: Dartagnan resolves the variable of
  // an assumption to a memory object and the stores to it, a local it keeps
  // in a register has neither, and it reads the assumption as false
  // (order-flag-before-result and cta-rate-limit-guard: confirmed with the
  // function_return waypoint, rejected with "offset == 994"/"u == ...").
  if(
    ns.lookup(identifier, symbol) || symbol->base_name.empty() ||
    !symbol->is_static_lifetime)
    return {};
  // the fall-through path from the assignment to the next step
  auto pc = step.pc;
  for(++pc; pc != next.pc; ++pc)
  {
    if(
      pc->is_end_function() || pc->is_goto() || pc->is_function_call() ||
      pc->is_set_return_value() || pc->is_start_thread() || pc->is_throw() ||
      pc->is_catch() || pc->is_atomic_begin() || pc->is_atomic_end())
      return {};
    if(
      pc->is_dead() && pc->dead_symbol().get_identifier() == identifier)
      return {};
    if(pc->is_assign() || pc->is_decl())
      return {};
  }
  // the name has to mean the variable there: no local of another scope with
  // the same base name in the function (a global is shadowed by any)
  const std::string prefix = id2string(step.function_id) + "::";
  std::size_t same_name = 0;
  for(const auto &entry : ns.get_symbol_table().symbols)
  {
    if(entry.second.base_name != symbol->base_name)
      continue;
    const std::string id = id2string(entry.first);
    if(id.rfind(prefix, 0) == 0 || entry.second.is_static_lifetime)
      ++same_name;
  }
  if(same_name != 1)
    return {};
  return id2string(symbol->base_name);
}

/// One waypoint in flow style, so that a segment is one line of the witness
static std::string waypoint_yaml(const waypointt &waypoint)
{
  std::string result = "{waypoint: {type: " + quoted(waypoint.type) +
                       ", action: 'follow', location: {file_name: " +
                       quoted(base_name(id2string(waypoint.location.get_file()))) +
                       ", line: " +
                       (waypoint.line != 0 ? std::to_string(waypoint.line)
                                           : id2string(waypoint.location.get_line()));
  if(waypoint.column != 0)
    result += ", column: " + std::to_string(waypoint.column);
  result += "}";
  if(!waypoint.constraint.empty())
    result += ", constraint: {value: " + quoted(waypoint.constraint) +
              ", format: " +
              (waypoint.type == "assumption" ? "'c_expression'"
                                             : "'ext_c_expression'") +
              "}";
  return result + ", thread_id: " + std::to_string(waypoint.thread_id) + "}}";
}

bool yaml_violation_content(
  const goto_tracet &goto_trace,
  const namespacet &ns,
  std::ostream &out,
  bool with_values)
{
  // the failing assertion: the trace ends with it
  auto failed = goto_trace.steps.end();
  for(auto it = goto_trace.steps.begin(); it != goto_trace.steps.end(); ++it)
  {
    if(it->is_assert() && !it->cond_value)
      failed = it;
  }
  if(failed == goto_trace.steps.end())
    return false;
  // Under --rounds the race assertion is made at the first step of the
  // equation (lazy_pot::handling_datarace), so its property id is whatever
  // that step's is -- `.recursion` on a plain main; only its comment names it.
  const bool data_race =
    failed->comment == "datarace" ||
    id2string(failed->property_id).find("datarace") != std::string::npos;

  // the steps the witness points to as the violation
  std::vector<goto_tracet::stepst::const_iterator> target_steps;
  // where the target goes when the trace does not show the call of
  // reach_error (line, column); (0, 0) otherwise
  std::pair<std::size_t, std::size_t> reach_error_call{0, 0};
  if(data_race)
  {
    // the two racing accesses: shared accesses reach the trace only as the
    // pair the datarace constraint blames
    auto second = goto_trace.steps.end();
    auto first = goto_trace.steps.end();
    // Under --cbmc-memory-model the trace holds every shared access, not
    // only the blamed pair; the race assertion names the two lines ("... on
    // variable v between line A and line B"). The pair is the last access
    // at line A and an access at line B of another thread, the latest such.
    std::size_t line_a = 0, line_b = 0;
    {
      const std::string &c = failed->comment;
      const std::string key = "between line ";
      const auto pa = c.find(key);
      const auto pb = pa == std::string::npos ? pa : c.find(" and line ", pa);
      if(pa != std::string::npos && pb != std::string::npos)
      {
        line_a = std::strtoul(c.c_str() + pa + key.size(), nullptr, 10);
        line_b = std::strtoul(c.c_str() + pb + 10, nullptr, 10);
      }
    }
    const auto line_of = [](goto_tracet::stepst::const_iterator it) {
      return std::strtoul(
        id2string(it->pc->source_location().get_line()).c_str(), nullptr, 10);
    };
    // shared accesses appear as assignments in that trace, and a read in a
    // condition as no step of its own (the race assertion carries its line):
    // any step at the line in the program file (not the library), except
    // function calls and returns
    const auto is_access = [](goto_tracet::stepst::const_iterator it) {
      if(
        it->type == goto_trace_stept::typet::FUNCTION_CALL ||
        it->type == goto_trace_stept::typet::FUNCTION_RETURN)
      {
        return false;
      }
      const std::string file = id2string(it->pc->source_location().get_file());
      return !file.empty() && file.rfind("<builtin", 0) != 0;
    };
    if(line_a != 0 && line_b != 0)
    {
      for(auto x = goto_trace.steps.begin(); x != goto_trace.steps.end(); ++x)
      {
        if(!is_access(x) || line_of(x) != line_a)
          continue;
        for(auto y = goto_trace.steps.begin(); y != goto_trace.steps.end(); ++y)
        {
          if(
            !is_access(y) || line_of(y) != line_b ||
            y->thread_nr == x->thread_nr)
          {
            continue;
          }
          first = x;
          second = y;
        }
      }
      // keep the trace order of the two
      if(first != goto_trace.steps.end() &&
         std::distance(goto_trace.steps.begin(), second) <
           std::distance(goto_trace.steps.begin(), first))
        std::swap(first, second);
    }
    if(first == goto_trace.steps.end())
    {
      for(auto it = goto_trace.steps.begin(); it != goto_trace.steps.end(); ++it)
      {
        if(!it->is_shared_read() && !it->is_shared_write())
          continue;
        if(second == goto_trace.steps.end() || second->thread_nr != it->thread_nr)
          first = second;
        second = it;
      }
    }
    if(first == goto_trace.steps.end())
      return false;
    target_steps = {first, second};
  }
  else
  {
    // unreach-call fails inside reach_error, or in a function it calls --
    // assert(0) in a .c task fails in the library's __assert_fail -- and the
    // violation is the call of reach_error. The target was the assertion
    // there (line of reach_error's body), which ESBMC rejects: it confirmed
    // unreach-reachable-capacity-input-scanf with the target on the call.
    // The calls open in the failing thread, innermost last:
    std::vector<goto_tracet::stepst::const_iterator> open_calls;
    for(auto it = goto_trace.steps.begin(); it != failed; ++it)
    {
      if(it->thread_nr != failed->thread_nr)
        continue;
      if(it->type == goto_trace_stept::typet::FUNCTION_CALL)
        open_calls.push_back(it);
      else if(
        it->type == goto_trace_stept::typet::FUNCTION_RETURN &&
        !open_calls.empty())
        open_calls.pop_back();
    }
    auto at = failed;
    for(const auto &call : open_calls)
    {
      if(call->called_function == "reach_error")
      {
        at = call;
        break;
      }
    }
    target_steps = {at};
    // Under --rounds the trace can lack the calls that led to the failure
    // (unreach-reachable-capacity-input-scanf: the barrier wait, then the
    // failed assertion in reach_error): the call is then the only one in the
    // source, if there is only one.
    if(at == failed && failed->function_id == "reach_error")
      reach_error_call =
        only_call_site(failed->pc->source_location(), "reach_error");
  }

  // witness thread ids of the trace threads, assigned at their creation
  std::map<unsigned, std::size_t> thread_id{{0, 0}};

  // A thread created and joined right away runs as a plain call in the
  // thread that creates it (goto_convert_functions.cpp, the create/join
  // collapse), and the trace numbers its steps as that thread's. For the
  // witness it is a thread of its own: from the call to its return, the steps
  // of the trace thread belong to it. Per trace thread, the threads such calls
  // opened, with the call depth at which each returns.
  std::map<unsigned, std::vector<std::pair<std::size_t, std::size_t>>> inside;
  std::map<unsigned, std::size_t> depth;
  const auto id_of = [&](unsigned trace_thread) -> optionalt<std::size_t> {
    const auto &open = inside[trace_thread];
    if(!open.empty())
      return open.back().first;
    const auto id = thread_id.find(trace_thread);
    if(id == thread_id.end())
      return {};
    return id->second;
  };

  // Registrations in trace order; the creator of registration k (1-based) is
  // creator[k-1], a registration number itself (0 = main).
  std::vector<waypointt> registrations;
  std::vector<std::size_t> registration_step;
  std::vector<waypointt> targets;
  // With with_values, the values the program read from __VERIFIER_nondet_*,
  // as function_return waypoints, each with its position in the trace.
  // Without them a validator that executes the program
  // (ConcurrentWitness2Test) runs it on inputs of its own, all 0:
  // pthread-overflow/barrier-reuse-no-reset was confirmed only with them.
  // UAutomizer, though, rejected five goblint race_reach witnesses with them
  // that it confirmed without (unreach-call, same build).
  std::vector<std::pair<std::size_t, waypointt>> values;
  std::size_t step_nr = 0;
  // whether main has created a thread yet: before, no other thread exists
  // (any other thread is created by main or by a thread main created)
  bool main_has_created = false;
  const auto register_thread = [&](
                                 const source_locationt &location,
                                 std::size_t creator) {
    // The line where the call begins, without a column. The format points a
    // function_enter at the parenthesis that closes the call, and its line was
    // written; but the validators match a thread creation by the line of the
    // call: on pthread/reorder_2-race, where the call of pthread_create goes
    // on over two lines, Dartagnan (the 2027 build) found no creation on the
    // second and answered PASS three times out of three, and confirmed the
    // same witness with the first line twice out of two; CPAchecker matched
    // reorder_2 only on the first line too. With any column CPAchecker matches
    // no edge at all ("No CFAEdge could be matched for the function enter
    // waypoint"); the column is optional.
    registrations.push_back({"function_enter", location, 0, 0, creator});
    registration_step.push_back(step_nr);
    return registrations.size();
  };
  for(auto it = goto_trace.steps.begin(); it != goto_trace.steps.end();
      ++it, ++step_nr)
  {
    if(
      with_values && it->type == goto_trace_stept::typet::ASSIGNMENT &&
      is_nondet_call_result(*it->pc) &&
      it->full_lhs_value.is_constant() &&
      (it->full_lhs_value.type().id() == ID_signedbv ||
       it->full_lhs_value.type().id() == ID_unsignedbv ||
       it->full_lhs_value.type().id() == ID_c_bool ||
       it->full_lhs_value.type().id() == ID_bool))
    {
      const source_locationt &location = it->pc->source_location();
      const auto id = id_of(it->thread_nr);
      const auto value =
        it->full_lhs_value.type().id() == ID_bool
          ? mp_integer{it->full_lhs_value.is_true() ? 1 : 0}
          : numeric_cast<mp_integer>(it->full_lhs_value);
      // the next step of the thread at another line: the next statement
      auto next = std::next(it);
      while(next != goto_trace.steps.end() &&
            (next->thread_nr != it->thread_nr ||
             !usable(next->pc->source_location()) ||
             next->pc->source_location().get_line() == location.get_line()))
        ++next;
      const auto variable =
        !main_has_created && it->thread_nr == 0 && inside[0].empty() &&
            next != goto_trace.steps.end()
          ? assumption_variable(*it, *next, ns)
          : optionalt<std::string>{};
      if(usable(location) && id.has_value() && value.has_value())
      {
        if(variable.has_value())
        {
          values.emplace_back(
            step_nr,
            waypointt{
              "assumption", next->pc->source_location(), 0, 0, *id,
              *variable + " == " + integer2string(*value)});
        }
        else
        {
          values.emplace_back(
            step_nr,
            waypointt{
              "function_return", location, 0, 0, *id,
              "\\result == " + integer2string(*value)});
        }
      }
    }
    for(const auto &target : target_steps)
    {
      if(target != it)
        continue;
      const source_locationt &location = it->pc->source_location();
      const auto id = id_of(it->thread_nr);
      if(!usable(location) || !id.has_value())
        return false;
      targets.push_back(
        {"target", location, reach_error_call.second, reach_error_call.first,
         *id});
    }

    if(it->type == goto_trace_stept::typet::SPAWN)
    {
      if(it->thread_nr == 0)
        main_has_created = true;
      const source_locationt &location = it->spawn_call_location;
      const auto creator = id_of(it->thread_nr);
      if(usable(location) && creator.has_value())
        thread_id.emplace(
          it->spawned_thread_nr, register_thread(location, *creator));
      continue;
    }
    if(it->type == goto_trace_stept::typet::FUNCTION_RETURN)
    {
      auto &open = inside[it->thread_nr];
      if(!open.empty() && open.back().second == depth[it->thread_nr])
        open.pop_back();
      --depth[it->thread_nr];
      continue;
    }
    if(it->type != goto_trace_stept::typet::FUNCTION_CALL)
      continue;
    ++depth[it->thread_nr];

    const source_locationt &location = it->pc->source_location();
    if(!location.get_bool("#collapsed_pthread_create"))
      continue;
    if(it->thread_nr == 0)
      main_has_created = true;
    const auto creator = id_of(it->thread_nr);
    if(!usable(location) || !creator.has_value())
      continue;
    inside[it->thread_nr].emplace_back(
      register_thread(location, *creator), depth[it->thread_nr]);
  }
  if(targets.size() != target_steps.size())
    return false;
  // A race leaves its two accesses unordered, and so does the model: which
  // comes first in the trace depends on the solver (adding the pthread_join
  // result to the pthread model swapped the pair of yaml_witness_datarace_
  // rounds). ESBMC confirmed that witness with the lower thread first and
  // rejected it the other way round; list them that way, so that the
  // witness does not change with the solver's choice.
  if(data_race)
  {
    std::stable_sort(
      targets.begin(), targets.end(),
      [](const waypointt &a, const waypointt &b) {
        return a.thread_id < b.thread_id;
      });
  }

  // Registered are the threads of the violation and the threads that
  // created them, or every thread when main creates them all. The time a
  // spawn gets in the trace is not precise (it has no clock of its own), so
  // another thread's creation could be placed before one it in fact follows,
  // and a witness that demands that order describes no execution; such a
  // thread is left unnamed, which the format allows. When main creates every thread, all
  // creations are ordered by main's own program order, so all of them can be
  // named, and they have to be when the violation needs threads other than
  // the failing one: pthread-complex/safestack_relacy fails when two of its
  // three threads pop the same cell, and Dartagnan answered unknown with the
  // failing thread alone named and confirmed with all three. A creator is
  // registered before what it creates.
  std::vector<bool> needed(registrations.size() + 1, false);
  for(const auto &target : targets)
  {
    for(std::size_t k = target.thread_id; k != 0 && !needed[k];
        k = registrations[k - 1].thread_id)
    {
      needed[k] = true;
    }
  }
  if(std::all_of(
       registrations.begin(), registrations.end(),
       [](const waypointt &r) { return r.thread_id == 0; }))
  {
    std::fill(needed.begin(), needed.end(), true);
  }
  std::vector<std::size_t> order;
  std::vector<std::size_t> renumbered(registrations.size() + 1, 0);
  for(bool progress = true; progress;)
  {
    progress = false;
    for(std::size_t k = 1; k <= registrations.size(); ++k)
    {
      const std::size_t creator = registrations[k - 1].thread_id;
      if(
        needed[k] && renumbered[k] == 0 &&
        (creator == 0 || renumbered[creator] != 0))
      {
        order.push_back(k);
        renumbered[k] = order.size();
        progress = true;
      }
    }
  }

  // The values in trace order, each in its own segment, among the thread
  // creations; a value of a thread is written once that thread is named, and
  // never for a thread the witness leaves unnamed.
  std::vector<bool> named(registrations.size() + 1, false);
  named[0] = true;
  std::size_t next_value = 0;
  std::vector<bool> written(values.size(), false);
  const auto write_values = [&](std::size_t before_step) {
    for(std::size_t v = next_value; v < values.size(); ++v)
    {
      if(values[v].first >= before_step)
        break;
      const std::size_t k = values[v].second.thread_id;
      if(written[v] || !named[k] || (k != 0 && renumbered[k] == 0))
        continue;
      waypointt waypoint = values[v].second;
      waypoint.thread_id = renumbered[k];
      out << "- segment: [" << waypoint_yaml(waypoint) << "]\n";
      written[v] = true;
    }
    while(next_value < values.size() && written[next_value])
      ++next_value;
  };
  for(const std::size_t k : order)
  {
    write_values(registration_step[k - 1]);
    named[k] = true;
    waypointt waypoint = registrations[k - 1];
    waypoint.thread_id = renumbered[waypoint.thread_id];
    out << "- segment: [" << waypoint_yaml(waypoint) << "]\n";
  }
  write_values(step_nr);
  out << "- segment: [";
  for(std::size_t i = 0; i < targets.size(); ++i)
  {
    waypointt waypoint = targets[i];
    waypoint.thread_id = renumbered[waypoint.thread_id];
    out << (i == 0 ? "" : ", ") << waypoint_yaml(waypoint);
  }
  out << "]\n";
  return true;
}
