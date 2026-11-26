/*******************************************************************\

Module: Memory model for partial order concurrency

\*******************************************************************/

/// \file
/// --hybrid-array-rf: under --round-clock, a read of an array element is
/// answered by the latest write to that element, instead of making the whole
/// array read equal to the whole array written.

#include "memory_model_sc.h"

#include <util/std_expr.h>

#include <functional>
#include <map>
#include <set>
#include <utility>

/// An array object of the program (`a`, `memory`), a write `a#4 = with(a#3, i,
/// v)` and a read `a#5` used as `a#5[j]`. CBMC's memory model makes the read
/// equal to some write as whole arrays, `a#5 = a#4`, one array equality per
/// read-write pair; the array decision procedure then relates every index used
/// on any version to every version, and the formula grows with the number of
/// read-write pairs times the number of indices (25_stack_longer-1, unwind 3,
/// two rounds: 7.9 M clauses).
///
/// When every use of a read version is an element read `a#5[j]`, the element
/// read gets one fresh value e and the read needs no array value at all: e is
/// the value written by the latest write w to element j before the read,
///
///   guard(r) && vis(w) && no w' with vis(w') and w before w'  ->  e = v(w)
///   vis(w) = guard(w) && cond(w) && i(w) = j && w before r
///
/// with "before" the round order (round, thread, program order), which is
/// total across threads, and program order inside a thread. A write that is
/// not a point update (an initialiser, a merge, an unknown write) writes every
/// element: its i(w) = j is true and v(w) = a#w[j]. The point update of a write
/// is a read-modify-write of the whole array in the SSA, `with(a#3, i, v)`;
/// its read happens in the same round as the write and the thread's events of
/// one round are contiguous, so no other thread writes between them and only
/// element i changes -- the same as C's `a[i] = v`.
///
/// Preconditions (otherwise the object keeps CBMC's encoding): every use of a
/// read version, or of a copy of it, is the array of an `index`, the base of a
/// point update, or the right-hand side of a copy.
void memory_model_sct::element_read_from(
  symex_target_equationt &equation,
  message_handlert &message_handler)
{
  messaget log{message_handler};

  // definitions of SSA versions
  std::map<irep_idt, eventst::iterator> definition;
  for(auto s = equation.SSA_steps.begin(); s != equation.SSA_steps.end(); ++s)
    if(s->is_assignment() && s->ssa_lhs.id() == ID_symbol)
      definition[s->ssa_lhs.get_identifier()] = s;

  for(const auto &address : address_map)
  {
    const auto &reads = address.second.reads;
    const auto &writes = address.second.writes;
    if(reads.empty() || writes.empty())
      continue;
    if(writes.front()->ssa_lhs.type().id() != ID_array)
      continue;

    // read versions and their copies -> the read event
    std::map<irep_idt, event_it> read_of;
    for(const auto &r : reads)
      read_of[r->ssa_lhs.get_identifier()] = r;
    std::set<eventst::const_iterator> copies;
    for(auto s = equation.SSA_steps.begin(); s != equation.SSA_steps.end(); ++s)
    {
      if(
        s->is_assignment() && s->ssa_lhs.id() == ID_symbol &&
        s->ssa_rhs.id() == ID_symbol)
      {
        const auto it = read_of.find(to_symbol_expr(s->ssa_rhs).get_identifier());
        if(it != read_of.end())
        {
          read_of[s->ssa_lhs.get_identifier()] = it->second;
          copies.insert(s);
        }
      }
    }

    // each write: condition, index (nil: every element), value
    struct point_writet
    {
      event_it w;
      exprt cond, index, value;
    };
    std::vector<point_writet> point_writes;
    std::set<eventst::const_iterator> point_definitions;
    const auto is_read_version = [&](const exprt &e) {
      return e.id() == ID_symbol &&
             read_of.count(to_symbol_expr(e).get_identifier()) != 0;
    };
    bool opaque = false;
    for(const auto &w : writes)
    {
      // a write of a copy of a read: its value is the whole array read
      if(read_of.count(w->ssa_lhs.get_identifier()) != 0)
        opaque = true;
      point_writet pw{w, true_exprt{}, nil_exprt{}, nil_exprt{}};
      const auto d = definition.find(w->ssa_lhs.get_identifier());
      if(d != definition.end())
      {
        const exprt &rhs = d->second->ssa_rhs;
        const auto point = [&](const exprt &e) {
          return e.id() == ID_with && e.operands().size() == 3 &&
                 is_read_version(e.operands()[0]);
        };
        if(point(rhs))
        {
          pw.index = rhs.operands()[1];
          pw.value = rhs.operands()[2];
        }
        else if(rhs.id() == ID_if)
        {
          // c ? with(b, i, v) : b, either way round
          const if_exprt &ite = to_if_expr(rhs);
          if(point(ite.true_case()) && ite.false_case() == ite.true_case().operands()[0])
          {
            pw.cond = ite.cond();
            pw.index = ite.true_case().operands()[1];
            pw.value = ite.true_case().operands()[2];
          }
          else if(point(ite.false_case()) && ite.true_case() == ite.false_case().operands()[0])
          {
            pw.cond = not_exprt{ite.cond()};
            pw.index = ite.false_case().operands()[1];
            pw.value = ite.false_case().operands()[2];
          }
        }
        if(pw.index.is_not_nil())
          point_definitions.insert(d->second);
      }
      point_writes.push_back(pw);
    }

    // every use of a read version must be an element read
    std::function<void(const exprt &)> scan = [&](const exprt &e) {
      if(opaque)
        return;
      if(e.id() == ID_index && is_read_version(to_index_expr(e).array()))
      {
        scan(to_index_expr(e).index());
        return;
      }
      if(e.id() == ID_with && !e.operands().empty() && is_read_version(e.operands()[0]))
      {
        // a point update outside a write's definition: not handled
        opaque = true;
        return;
      }
      if(is_read_version(e))
      {
        opaque = true;
        return;
      }
      for(const auto &op : e.operands())
        scan(op);
    };
    for(auto s = equation.SSA_steps.begin(); s != equation.SSA_steps.end() && !opaque; ++s)
    {
      // the path condition of every step, shared accesses included: the
      // memory model copies an event's guard into its own constraints
      if(s->guard.is_not_nil())
        scan(s->guard);
      if(copies.count(s) != 0 || s->is_shared_read() || s->is_shared_write())
        continue;
      if(point_definitions.count(s) != 0)
      {
        const exprt &rhs = s->ssa_rhs;
        const exprt &upd = rhs.id() == ID_if
                             ? (rhs.operands()[1].id() == ID_with ? rhs.operands()[1]
                                                                  : rhs.operands()[2])
                             : rhs;
        if(rhs.id() == ID_if)
          scan(rhs.operands()[0]);
        scan(upd.operands()[1]);
        scan(upd.operands()[2]);
      }
      else
      {
        if(s->ssa_rhs.is_not_nil())
          scan(s->ssa_rhs);
        if(s->cond_expr.is_not_nil() && !s->is_assignment())
          scan(s->cond_expr);
      }
    }
    if(opaque)
    {
      log.statistics() << "Element read-from: " << address.first
                       << " declined (array used as a whole)" << messaget::eom;
      continue;
    }

    // one value per element read (read event, index), substituted everywhere
    const typet &element_type = to_array_type(writes.front()->ssa_lhs.type()).element_type();
    std::map<std::pair<irep_idt, exprt>, symbol_exprt> element_value;
    std::vector<std::tuple<event_it, exprt, symbol_exprt>> element_reads;
    // Whether a read version occurs in e, searched without unsharing: taking
    // operands() of a non-const expression copies every shared subtree, and
    // walking all steps that way ran out of 10 GB on barrier_3t.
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
        const event_it r = read_of.at(to_symbol_expr(to_index_expr(e).array()).get_identifier());
        const exprt &j = to_index_expr(e).index();
        const auto key = std::make_pair(r->ssa_lhs.get_identifier(), j);
        auto it = element_value.find(key);
        if(it == element_value.end())
        {
          symbol_exprt v(
            "memory_model::element_rf" + std::to_string(element_value.size()) + "_" +
              id2string(address.first),
            element_type);
          it = element_value.emplace(key, v).first;
          element_reads.emplace_back(r, j, v);
        }
        e = it->second;
      }
    };
    for(auto s = equation.SSA_steps.begin(); s != equation.SSA_steps.end(); ++s)
    {
      substitute(s->guard);
      if(copies.count(s) != 0 || s->is_shared_read() || s->is_shared_write())
        continue;
      substitute(s->ssa_rhs);
      substitute(s->cond_expr);
    }
    // the point writes' index and value were substituted in place; read them again
    for(auto &pw : point_writes)
    {
      const auto d = definition.find(pw.w->ssa_lhs.get_identifier());
      if(pw.index.is_nil() || d == definition.end())
        continue;
      const exprt &rhs = d->second->ssa_rhs;
      const exprt &upd = rhs.id() == ID_if
                           ? (rhs.operands()[1].id() == ID_with ? rhs.operands()[1]
                                                                : rhs.operands()[2])
                           : rhs;
      pw.index = upd.operands()[1];
      pw.value = upd.operands()[2];
      if(rhs.id() == ID_if)
        pw.cond = rhs.operands()[1].id() == ID_with ? rhs.operands()[0]
                                                    : not_exprt{rhs.operands()[0]};
    }

    const auto order = [&](event_it e1, event_it e2) -> exprt {
      if(e1->source.thread_nr == e2->source.thread_nr)
        return numbering.at(e1) < numbering.at(e2) ? exprt{true_exprt{}}
                                                   : exprt{false_exprt{}};
      return before(e1, e2);
    };

    for(const auto &er : element_reads)
    {
      const event_it r = std::get<0>(er);
      const exprt &j = std::get<1>(er);
      const symbol_exprt &v = std::get<2>(er);
      std::vector<exprt> visible;
      for(const auto &pw : point_writes)
      {
        exprt::operandst c{pw.w->guard, pw.cond, order(pw.w, r)};
        if(pw.index.is_not_nil())
          c.push_back(equal_exprt{pw.index, typecast_exprt::conditional_cast(j, pw.index.type())});
        visible.push_back(conjunction(c));
      }
      for(std::size_t k = 0; k < point_writes.size(); ++k)
      {
        exprt::operandst latest{r->guard, visible[k]};
        for(std::size_t l = 0; l < point_writes.size(); ++l)
          if(l != k)
            latest.push_back(
              not_exprt{and_exprt{visible[l], order(point_writes[k].w, point_writes[l].w)}});
        const point_writet &pw = point_writes[k];
        const exprt value = pw.index.is_not_nil()
                              ? pw.value
                              : exprt{index_exprt{pw.w->ssa_lhs, j}};
        add_constraint(
          equation,
          implies_exprt{conjunction(latest), equal_exprt{v, typecast_exprt::conditional_cast(value, v.type())}},
          "element-rf",
          r->source);
      }
    }

    elementwise_addresses.insert(address.first);
    log.statistics() << "Element read-from: " << address.first << ", "
                     << element_reads.size() << " element reads, "
                     << point_writes.size() << " writes" << messaget::eom;
  }
}
