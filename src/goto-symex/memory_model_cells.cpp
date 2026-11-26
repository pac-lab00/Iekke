/*******************************************************************\

Module: Memory model for partial order concurrency

\*******************************************************************/

/// \file
/// --hybrid-array-rf with a Deagle ordering solver: element reads of arrays
/// answered on one virtual address per element read, so that the solver
/// derives from-read and write-serialisation per element, lazily.

#include "memory_model_sc.h"

#include <util/ssa_expr.h>
#include <util/std_expr.h>

#include <functional>
#include <map>
#include <set>
#include <utility>

/// A read r used as a#r[j] observes one element. Deagle's solvers derive
/// "no write in between" (from-read) for writes and reads of the same
/// address, and the address of an event is fixed by its name. An array
/// write a[i] = v and a read of a[j] are on the same element only when
/// i = j, which no address can say. So each element read gets an address of
/// its own, cell_n, with:
///
///   - a virtual read of cell_n placed with r, whose value replaces a#r[j];
///   - for every write w of a, a virtual write of cell_n placed with w, active
///     when w is and w writes element j (i(w) = j, and w's own condition), and
///     writing v(w) -- or a#w[j] when w is not a point update;
///
/// each original event and its virtual events in one atomic section, so that
/// nothing happens between them. On cell_n the solver's rules are those of a
/// scalar, and they are the rules of element j: the latest active write
/// before the read is the latest write to element j. The array's own reads
/// are then not answered at all (read_from skips the object); its writes keep
/// their events, for the order and the races.
///
/// The cost moves from one from-read rule per (read, write, write) of the
/// array, eager, to one virtual write per (element read, write) and the
/// solver's lazy rules on each cell.
///
/// Preconditions as for element_read_from: every use of a read version, or of
/// a copy of it, is an element read, the base of a point update, or a copy.
/// Runs before build_event_lists, so the virtual events are ordinary events
/// for everything after it.
void memory_model_sct::virtual_cells(
  symex_target_equationt &equation,
  message_handlert &message_handler)
{
  messaget log{message_handler};
  using stept = eventst::iterator;

  // shared events per object, in equation order
  std::map<irep_idt, std::vector<stept>> reads_of_object, writes_of_object;
  // the sections of virtual events are not the program's: numbered as the
  // store sections symex makes, so in_program_atomic_section says no
  std::size_t atomic_max = SSA_stept::first_store_atomic_section;
  for(auto s = equation.SSA_steps.begin(); s != equation.SSA_steps.end(); ++s)
  {
    atomic_max = std::max<std::size_t>(atomic_max, s->atomic_section_id);
    if(s->is_shared_read())
      reads_of_object[remove_level_2(s->ssa_lhs).get_identifier()].push_back(s);
    else if(s->is_shared_write())
      writes_of_object[remove_level_2(s->ssa_lhs).get_identifier()].push_back(s);
  }
  // the atomic section of an original event and its virtual ones
  std::map<const SSA_stept *, std::size_t> section_of;
  const auto section = [&](stept e) -> std::size_t {
    if(e->atomic_section_id != 0)
      return e->atomic_section_id;
    auto it = section_of.find(&*e);
    if(it == section_of.end())
      it = section_of.emplace(&*e, ++atomic_max).first;
    return it->second;
  };

  std::map<irep_idt, stept> definition;
  for(auto s = equation.SSA_steps.begin(); s != equation.SSA_steps.end(); ++s)
    if(s->is_assignment() && s->ssa_lhs.id() == ID_symbol)
      definition[s->ssa_lhs.get_identifier()] = s;

  std::size_t cell_count = 0;
  // virtual events to insert after an original event
  std::map<const SSA_stept *, std::vector<SSA_stept>> after;
  std::vector<std::pair<exprt, symex_targett::sourcet>> value_constraints;

  for(const auto &object : writes_of_object)
  {
    const auto &writes = object.second;
    const auto rit = reads_of_object.find(object.first);
    if(rit == reads_of_object.end() || writes.empty())
      continue;
    const auto &reads = rit->second;
    if(writes.front()->ssa_lhs.type().id() != ID_array)
      continue;

    std::map<irep_idt, stept> read_of;
    for(const auto &r : reads)
      read_of[r->ssa_lhs.get_identifier()] = r;
    std::set<const SSA_stept *> copies;
    for(auto s = equation.SSA_steps.begin(); s != equation.SSA_steps.end(); ++s)
      if(
        s->is_assignment() && s->ssa_lhs.id() == ID_symbol &&
        s->ssa_rhs.id() == ID_symbol)
      {
        const auto it = read_of.find(to_symbol_expr(s->ssa_rhs).get_identifier());
        if(it != read_of.end())
        {
          read_of[s->ssa_lhs.get_identifier()] = it->second;
          copies.insert(&*s);
        }
      }
    const auto is_read_version = [&](const exprt &e) {
      return e.id() == ID_symbol &&
             read_of.count(to_symbol_expr(e).get_identifier()) != 0;
    };

    // the point update a write's definition makes: (with, condition)
    const auto point_update =
      [&](const exprt &rhs) -> std::pair<const exprt *, exprt> {
      const auto point = [&](const exprt &e) {
        return e.id() == ID_with && e.operands().size() == 3 &&
               is_read_version(e.operands()[0]);
      };
      if(point(rhs))
        return {&rhs, true_exprt{}};
      if(rhs.id() == ID_if)
      {
        const if_exprt &ite = to_if_expr(rhs);
        if(point(ite.true_case()) && ite.false_case() == ite.true_case().operands()[0])
          return {&ite.true_case(), ite.cond()};
        if(point(ite.false_case()) && ite.true_case() == ite.false_case().operands()[0])
          return {&ite.false_case(), not_exprt{ite.cond()}};
      }
      return {nullptr, nil_exprt{}};
    };

    bool opaque = false;
    std::set<const SSA_stept *> point_definitions;
    for(const auto &w : writes)
    {
      if(read_of.count(w->ssa_lhs.get_identifier()) != 0)
        opaque = true; // a write of a copy of a read: the whole array read
      const auto d = definition.find(w->ssa_lhs.get_identifier());
      if(d != definition.end() && point_update(d->second->ssa_rhs).first)
        point_definitions.insert(&*d->second);
    }

    std::function<void(const exprt &)> scan = [&](const exprt &e) {
      if(opaque)
        return;
      if(e.id() == ID_index && is_read_version(to_index_expr(e).array()))
      {
        scan(to_index_expr(e).index());
        return;
      }
      if(is_read_version(e) || (e.id() == ID_with && !e.operands().empty() &&
                                is_read_version(e.operands()[0])))
      {
        opaque = true;
        return;
      }
      for(const auto &op : e.operands())
        scan(op);
    };
    for(auto s = equation.SSA_steps.begin(); s != equation.SSA_steps.end() && !opaque; ++s)
    {
      if(s->guard.is_not_nil())
        scan(s->guard);
      if(copies.count(&*s) != 0 || s->is_shared_read() || s->is_shared_write())
        continue;
      if(point_definitions.count(&*s) != 0)
      {
        const auto pu = point_update(s->ssa_rhs);
        scan(pu.second);
        scan(pu.first->operands()[1]);
        scan(pu.first->operands()[2]);
        continue;
      }
      if(s->ssa_rhs.is_not_nil())
        scan(s->ssa_rhs);
      if(s->cond_expr.is_not_nil() && !s->is_assignment())
        scan(s->cond_expr);
    }
    if(opaque)
    {
      log.statistics() << "Virtual cells: " << object.first
                       << " declined (array used as a whole)" << messaget::eom;
      continue;
    }

    // element reads -> the value of their cell's virtual read
    const typet &element_type =
      to_array_type(writes.front()->ssa_lhs.type()).element_type();
    std::map<std::pair<irep_idt, exprt>, ssa_exprt> cell_value;
    std::vector<std::tuple<stept, exprt, ssa_exprt, irep_idt>> element_reads;
    std::function<bool(const exprt &)> mentions = [&](const exprt &e) {
      if(is_read_version(e))
        return true;
      for(const auto &op : e.operands())
        if(mentions(op))
          return true;
      return false;
    };
    std::function<void(exprt &)> substitute = [&](exprt &e) {
      if(!mentions(std::as_const(e)))
        return;
      for(auto &op : e.operands())
        substitute(op);
      if(e.id() == ID_index && is_read_version(to_index_expr(e).array()))
      {
        const stept r =
          read_of.at(to_symbol_expr(to_index_expr(e).array()).get_identifier());
        const exprt &j = to_index_expr(e).index();
        const auto key = std::make_pair(r->ssa_lhs.get_identifier(), j);
        auto it = cell_value.find(key);
        if(it == cell_value.end())
        {
          const irep_idt cell =
            "memory_model::cell" + std::to_string(cell_count++);
          ssa_exprt v{symbol_exprt{cell, element_type}};
          v.set_level_2(0);
          it = cell_value.emplace(key, v).first;
          element_reads.emplace_back(r, j, v, cell);
        }
        e = it->second;
      }
    };
    for(auto s = equation.SSA_steps.begin(); s != equation.SSA_steps.end(); ++s)
    {
      substitute(s->guard);
      if(copies.count(&*s) != 0 || s->is_shared_read() || s->is_shared_write())
        continue;
      substitute(s->ssa_rhs);
      substitute(s->cond_expr);
    }

    // virtual events
    for(const auto &er : element_reads)
    {
      const stept r = std::get<0>(er);
      const exprt &j = std::get<1>(er);
      const ssa_exprt &v = std::get<2>(er);
      const irep_idt &cell = std::get<3>(er);

      SSA_stept vr = *r;
      vr.ssa_lhs = v;
      vr.ssa_rhs.make_nil();
      vr.original_full_lhs.make_nil();
      vr.ssa_full_lhs.make_nil();
      vr.atomic_section_id = section(r);
      after[&*r].push_back(vr);

      std::size_t k = 1;
      for(const auto &w : writes)
      {
        exprt cond = true_exprt{};
        exprt value = index_exprt{w->ssa_lhs, j};
        const auto d = definition.find(w->ssa_lhs.get_identifier());
        if(d != definition.end())
        {
          const auto pu = point_update(d->second->ssa_rhs);
          if(pu.first)
          {
            const exprt &i = pu.first->operands()[1];
            cond = and_exprt{
              pu.second, equal_exprt{i, typecast_exprt::conditional_cast(j, i.type())}};
            value = pu.first->operands()[2];
          }
        }
        ssa_exprt x{symbol_exprt{cell, element_type}};
        x.set_level_2(k++);
        SSA_stept vw = *w;
        vw.ssa_lhs = x;
        vw.ssa_rhs.make_nil();
        vw.original_full_lhs.make_nil();
        vw.ssa_full_lhs.make_nil();
        // an unconditional write keeps its guard as it is: add_init_writes
        // tells a program's own initialisation by a guard that is true
        vw.guard = cond.is_true() ? w->guard : and_exprt{w->guard, cond};
        vw.atomic_section_id = section(w);
        after[&*w].push_back(vw);
        value_constraints.emplace_back(
          equal_exprt{x, typecast_exprt::conditional_cast(value, element_type)},
          w->source);
      }
    }

    elementwise_addresses.insert(object.first);
    log.statistics() << "Virtual cells: " << object.first << ", "
                     << element_reads.size() << " element reads x "
                     << writes.size() << " writes" << messaget::eom;
  }

  if(after.empty())
    return;

  // insert; an original event joins the atomic section of its virtual events
  for(auto s = equation.SSA_steps.begin(); s != equation.SSA_steps.end(); ++s)
  {
    const auto it = after.find(&*s);
    if(it == after.end())
      continue;
    s->atomic_section_id = it->second.front().atomic_section_id;
    auto next = std::next(s);
    for(const auto &v : it->second)
      equation.SSA_steps.insert(next, v);
    s = std::prev(next);
  }
  for(const auto &c : value_constraints)
    equation.constraint(c.first, "virtual-cell-value", c.second);
}
