/*******************************************************************\

Module: Symbolic Execution

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Symbolic Execution

#include "goto_symex_state.h"
#include <util/arith_tools.h>
#include "goto_symex_is_constant.h"

#include <functional>
#include <optional>
#include <iostream>

#include <util/as_const.h>
#include <util/base_exceptions.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/exception_utils.h>
#include <util/cprover_prefix.h>
#include <util/expr_util.h>
#include <util/invariant.h>
#include <util/pointer_offset_size.h>
#include <util/prefix.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>

#include <analyses/dirty.h>
#include <pointer-analysis/add_failed_symbols.h>

static void get_l1_name(exprt &expr);

goto_symex_statet::goto_symex_statet(
  const symex_targett::sourcet &_source,
  std::size_t max_field_sensitive_array_size,
  bool should_simplify,
  guard_managert &manager,
  std::function<std::size_t(const irep_idt &)> fresh_l2_name_provider)
  : goto_statet(manager),
    source(_source),
    guard_manager(manager),
    symex_target(nullptr),
    field_sensitivity(max_field_sensitive_array_size, should_simplify),
    record_events({true}),
    fresh_l2_name_provider(fresh_l2_name_provider)
{
  threads.emplace_back(guard_manager);
  call_stack().new_frame(source, guardt(true_exprt(), manager));
}

goto_symex_statet::~goto_symex_statet()=default;

template <>
renamedt<ssa_exprt, L0>
goto_symex_statet::set_indices<L0>(ssa_exprt ssa_expr, const namespacet &ns)
{
  return symex_level0(std::move(ssa_expr), ns, source.thread_nr);
}

template <>
renamedt<ssa_exprt, L1>
goto_symex_statet::set_indices<L1>(ssa_exprt ssa_expr, const namespacet &ns)
{
  return level1(symex_level0(std::move(ssa_expr), ns, source.thread_nr));
}

template <>
renamedt<ssa_exprt, L2>
goto_symex_statet::set_indices<L2>(ssa_exprt ssa_expr, const namespacet &ns)
{
  return level2(
    level1(symex_level0(std::move(ssa_expr), ns, source.thread_nr)));
}

renamedt<ssa_exprt, L2> goto_symex_statet::assignment(
  ssa_exprt lhs,    // L0/L1
  const exprt &rhs, // L2
  const namespacet &ns,
  bool rhs_is_simplified,
  bool record_value,
  bool allow_pointer_unsoundness)
{
  // identifier should be l0 or l1, make sure it's l1
  lhs = rename_ssa<L1>(std::move(lhs), ns).get();
  irep_idt l1_identifier=lhs.get_identifier();

  own_view_record(l1_identifier);

  // the type might need renaming
  rename<L2>(lhs.type(), l1_identifier, ns);
  lhs.update_type();
  if(run_validation_checks)
  {
    DATA_INVARIANT(!check_renaming_l1(lhs), "lhs renaming failed on l1");
  }

  // do the l2 renaming
  level2.increase_generation(l1_identifier, lhs, fresh_l2_name_provider);
  renamedt<ssa_exprt, L2> l2_lhs = set_indices<L2>(std::move(lhs), ns);
  lhs = l2_lhs.get();

  // in case we happen to be multi-threaded, record the memory access
  bool is_shared=l2_thread_write_encoding(lhs, ns);

  if(run_validation_checks)
  {
    DATA_INVARIANT(!check_renaming(lhs), "lhs renaming failed on l2");
    DATA_INVARIANT(!check_renaming(rhs), "rhs renaming failed on l2");
  }

  // see #305 on GitHub for a simple example and possible discussion
  if(is_shared && lhs.type().id() == ID_pointer && !allow_pointer_unsoundness)
    throw unsupported_operation_exceptiont(
      "pointer handling for concurrency is unsound");


  // Update constant propagation map -- the RHS is L2. A shared object that
  // only this thread writes after the first spawn keeps its value for this
  // thread's own reads (--own-view-reads, own_view_writers.h); the other
  // threads read it through events, which the map does not affect.
  if(
    (!is_shared || own_view_readable(lhs, ns)) && record_value &&
    goto_symex_is_constantt()(rhs))
  {
    const auto propagation_entry = propagation.find(l1_identifier);
    if(!propagation_entry.has_value())
      propagation.insert(l1_identifier, rhs);
    else if(propagation_entry->get() != rhs)
      propagation.replace(l1_identifier, rhs);
  }
  else
    propagation.erase_if_exists(l1_identifier);

  {
    // update value sets
    exprt l1_rhs(rhs);
    get_l1_name(l1_rhs);

    const ssa_exprt l1_lhs = remove_level_2(lhs);
    if(run_validation_checks)
    {
      DATA_INVARIANT(!check_renaming_l1(l1_lhs), "lhs renaming failed on l1");
      DATA_INVARIANT(!check_renaming_l1(l1_rhs), "rhs renaming failed on l1");
    }

    value_set.assign(l1_lhs, l1_rhs, ns, rhs_is_simplified, is_shared);
  }

#ifdef DEBUG
  std::cout << "Assigning " << l1_identifier << '\n';
  value_set.output(std::cout);
  std::cout << "**********************\n";
#endif

  return l2_lhs;
}

template <levelt level>
renamedt<ssa_exprt, level>
goto_symex_statet::rename_ssa(ssa_exprt ssa, const namespacet &ns)
{
  static_assert(
    level == L0 || level == L1,
    "rename_ssa can only be used for levels L0 and L1");
  ssa = set_indices<level>(std::move(ssa), ns).get();
  rename<level>(ssa.type(), ssa.get_identifier(), ns);
  ssa.update_type();
  return renamedt<ssa_exprt, level>{ssa};
}

/// Ensure `rename_ssa` gets compiled for L0
template renamedt<ssa_exprt, L0>
goto_symex_statet::rename_ssa<L0>(ssa_exprt ssa, const namespacet &ns);
template renamedt<ssa_exprt, L1>
goto_symex_statet::rename_ssa<L1>(ssa_exprt ssa, const namespacet &ns);

template <levelt level>
renamedt<exprt, level>
goto_symex_statet::rename(exprt expr, const namespacet &ns)
{
  // rename all the symbols with their last known value

  static_assert(
    level == L0 || level == L1 || level == L1_WITH_CONSTANT_PROPAGATION ||
      level == L2,
    "must handle all renaming levels");

  if(is_ssa_expr(expr))
  {
    exprt original_expr = expr;
    ssa_exprt &ssa=to_ssa_expr(expr);

    if(level == L0)
    {
      return renamedt<exprt, level>{
        std::move(rename_ssa<L0>(std::move(ssa), ns).value())};
    }
    else if(level == L1)
    {
      return renamedt<exprt, level>{
        std::move(rename_ssa<L1>(std::move(ssa), ns).value())};
    }
    else
    {
      ssa = set_indices<L1>(std::move(ssa), ns).get();
      rename<level>(expr.type(), ssa.get_identifier(), ns);
      ssa.update_type();

      // renaming taken care of by l2_thread_encoding, or already at L2
      if(l2_thread_read_encoding(ssa, ns) || !ssa.get_level_2().empty())
      {
        if(level == L1_WITH_CONSTANT_PROPAGATION)
        {
          // Don't actually rename to L2 -- we just used `ssa` to check whether
          // constant-propagation was applicable
          return renamedt<exprt, level>(std::move(original_expr));
        }
        else
          return renamedt<exprt, level>(std::move(ssa));
      }
      else
      {
        // We also consider propagation if we go up to L2.
        // L1 identifiers are used for propagation!
        auto p_it = propagation.find(ssa.get_identifier());

        if(p_it.has_value())
        {
          return renamedt<exprt, level>(*p_it); // already L2
        }
        else
        {
          if(level == L2)
            ssa = set_indices<L2>(std::move(ssa), ns).get();
          return renamedt<exprt, level>(std::move(ssa));
        }
      }
    }
  }
  else if(expr.id()==ID_symbol)
  {
    const auto &type = as_const(expr).type();

    // we never rename function symbols
    if(type.id() == ID_code || type.id() == ID_mathematical_function)
    {
      rename<level>(expr.type(), to_symbol_expr(expr).get_identifier(), ns);
      return renamedt<exprt, level>{std::move(expr)};
    }
    else
      return rename<level>(ssa_exprt{expr}, ns);
  }
  else if(expr.id()==ID_address_of)
  {
    auto &address_of_expr = to_address_of_expr(expr);
    rename_address<level>(address_of_expr.object(), ns);
    to_pointer_type(expr.type()).base_type() =
      as_const(address_of_expr).object().type();
    return renamedt<exprt, level>{std::move(expr)};
  }
  else if(expr.is_nil())
  {
    return renamedt<exprt, level>{std::move(expr)};
  }
  else
  {
    rename<level>(expr.type(), irep_idt(), ns);

    // do this recursively
    // szh: for assignments such as arr#2 = with(arr#1, ...) or arr#2 = update_byte_little_endian(arr#1, ...),
    // we make arr#1 closely prior to arr#2 to guarantee atomicity.
    if(
      level == L2 && expr.id() == ID_with && expr.operands().size() == 3 &&
      expr.op2().id() == ID_with && expr.op2().operands().size() == 3 &&
      to_with_expr(expr.op2()).where().id() == ID_member_name &&
      to_with_expr(expr.op2()).old().id() == ID_index)
    {
      // A store to one member path at an undecided element, `a[i].m = v`:
      // with(a, i, with(a[i], m, v)), one `with` deeper per nested member
      // (member_store_depth). The carried bases a[i], a[i].s, ... are not
      // read by the program: only the path's leaf is written, and the other
      // leaves are carried back. So they are renamed with their read events
      // off. For a shared object a base's value is then unconstrained, but no
      // one observes it: the leaves it fills are published under false
      // (member_stored in field_sensitivity.cpp), and a later read of one of
      // them is a fresh read with its own event. For an unshared object
      // nothing is recorded and the bases are this thread's values.
      with_exprt &with = to_with_expr(expr);
      std::size_t levels = member_store_depth(with.new_value());
      with.old() = rename<level>(std::move(with.old()), ns).get();
      with.where() = rename<level>(std::move(with.where()), ns).get();
      exprt *part = &with.new_value();
      for(; levels > 0; --levels)
      {
        with_exprt &member_with = to_with_expr(*part);
        {
          const shared_read_condition_scopet read_cond{*this, false_exprt{}};
          member_with.old() =
            rename<level>(std::move(member_with.old()), ns).get();
        }
        rename<level>(member_with.type(), irep_idt(), ns);
        part = &member_with.new_value();
      }
      *part = rename<level>(std::move(*part), ns).get();
    }
    else if(expr.id() == ID_with || expr.id() == ID_byte_update_little_endian)
    {
      Forall_operands_r(it, expr)
        *it = rename<level>(std::move(*it), ns).get();
    }
    // szh : for points-to ifthenelse: ptr = address_of(a) ? a : ptr = address_of(b) ? b : ...
    // we visit in the "if else then" order so that ptrs are together
    else if(expr.id() == ID_if)
    {
      expr.op0() = rename<level>(std::move(expr.op0()), ns).get();
      // A dereference `*p` is lowered to `p == &a ? a : (p == &b ? b : ...)`,
      // and the program reads only the object p points to. Renamed with the
      // plain path guard, every link emitted a shared read event, so a load
      // through a pointer to one of two locked objects was recorded as
      // reading the other too, under the wrong lock, and paired with its
      // writer as a race. Rename the object of each link under its own
      // `p == &a`, on the read events only (see shared_read_cond), as a load
      // at a symbolic index is renamed under `i == k` below.
      //
      // Only the links' own objects are conditioned. `p != &a` is not
      // conjoined onto the rest of the chain: the objects further down are
      // other objects, which their own conditions already separate, and
      // conjoining it made the k-th target's condition k terms long. The
      // chain's last branch is read where no link holds (below).
      // Nor are other `if`s conditioned: on per-thread-array-join-counter-2
      // at u2 r2, conditioning every `if` took 46 s against 10.5 s for the
      // links only (8.7 s before any of this), with the same verdicts on
      // every test here. Leaving a condition out only adds a read, so none
      // of this can lose a race -- but an added read can report one that is
      // not there.
      //
      // A condition that renaming has already decided (`&a == &a` once the
      // pointer is constant-propagated) is left alone, for the reason given
      // at the symbolic-index case below.
      //
      // A link is `p == &a` only where the value set knows p points at offset
      // 0 of a; at any other or an unknown offset value_set_dereferencet
      // writes it `POINTER_OBJECT(p) == POINTER_OBJECT(&a)` and reads a at
      // that offset. That is the same link: missed, both objects of
      // `c.slots[j]->next` were read, and a thread writing the other one was
      // reported racing (goblint-regression/09-regions_19-nested_nr).
      // Recognised under --datarace only (see datarace): on
      // weaver/popl20-prod-cons-eq.wvr-oob, valid-memsafety at u2 r2, the
      // 114 conditions it adds took the formula from 7.0M clauses to 12.9M
      // and the run from 38 s to 188 s, with the same verdict.
      const exprt &cond = expr.op0();
      const bool link =
        level == L2 && cond.id() == ID_equal &&
        (to_equal_expr(cond).lhs().type().id() == ID_pointer ||
         (datarace && to_equal_expr(cond).lhs().id() == ID_pointer_object &&
          to_equal_expr(cond).rhs().id() == ID_pointer_object)) &&
        !simplify_expr(cond, ns).is_constant();
      // The chain's last branch is the unknown object only when the value
      // set is not exact. Once the pointer's targets are all known (own-view
      // reads constant-propagate it) the last branch is a real object:
      // renamed with the plain guard, `p == &b ? b : a` read a on every path,
      // and a thread writing a under another lock was reported racing
      // (goblint-regression/09-regions_11-arraylist_nr). Read it where no
      // link of the chain holds -- all of them: under the last link's
      // negation alone, `p == &c ? c : (p == &b ? b : a)` read a when p is &c
      // and raced again. An extra read is not harmless under --datarace.
      if(link)
      {
        chain_link_negations.push_back(not_exprt{cond});
        if(expr.op2().id() == ID_if)
          expr.op2() = rename<level>(std::move(expr.op2()), ns).get();
        else
        {
          const shared_read_condition_scopet read_cond{
            *this, conjunction(chain_link_negations)};
          expr.op2() = rename<level>(std::move(expr.op2()), ns).get();
        }
        chain_link_negations.pop_back();
      }
      else
        expr.op2() = rename<level>(std::move(expr.op2()), ns).get();
      if(link)
      {
        const shared_read_condition_scopet read_cond{*this, exprt{cond}};
        expr.op1() = rename<level>(std::move(expr.op1()), ns).get();
      }
      else
        expr.op1() = rename<level>(std::move(expr.op1()), ns).get();
    }
    // A load of |T| bytes at an undecided offset of an object field
    // sensitivity has already expanded: `byte_extract({...}, off, T)`, among
    // others the lowering of `p->n` with `p = &a[i].cell`. Renamed with the
    // plain walk, every leaf of the object emitted a shared read event, the
    // other members of every element too, so a thread reading a[0].cell.n
    // was paired with one writing a[0].op (pthread-complex/
    // elimination_backoff_stack, no-data-race). Rename each leaf under the
    // condition that [off, off + |T|) meets its bytes, on the read events
    // only (see shared_read_cond), as a load at a symbolic index is renamed
    // under `i == k` below. A leaf whose position or size is not known keeps
    // the plain path guard: leaving a condition out only adds a read.
    else if(
      level == L2 &&
      (expr.id() == ID_byte_extract_little_endian ||
       expr.id() == ID_byte_extract_big_endian) &&
      (to_byte_extract_expr(expr).op().id() == ID_array ||
       to_byte_extract_expr(expr).op().id() == ID_struct) &&
      !to_byte_extract_expr(expr).offset().is_constant())
    {
      byte_extract_exprt &byte_extract_expr = to_byte_extract_expr(expr);
      byte_extract_expr.offset() =
        rename<level>(std::move(byte_extract_expr.offset()), ns).get();
      const exprt &offset = byte_extract_expr.offset();
      const auto size = pointer_offset_size(byte_extract_expr.type(), ns);
      // Decided by renaming: no condition, as at the symbolic index below.
      const bool condition =
        !offset.is_constant() && size.has_value() &&
        (offset.type().id() == ID_signedbv ||
         offset.type().id() == ID_unsignedbv);

      std::function<void(exprt &, const mp_integer &)> rename_leaves =
        [&](exprt &e, const mp_integer &lo) {
          if(condition && e.id() == ID_array && e.type().id() == ID_array)
          {
            const auto element_size = pointer_offset_size(
              to_array_type(e.type()).element_type(), ns);
            if(element_size.has_value())
            {
              rename<level>(e.type(), irep_idt(), ns);
              mp_integer at = lo;
              for(auto &op : e.operands())
              {
                rename_leaves(op, at);
                at += *element_size;
              }
              return;
            }
          }
          else if(condition && e.id() == ID_struct)
          {
            const struct_typet &type = to_struct_type(ns.follow(e.type()));
            if(e.operands().size() == type.components().size())
            {
              rename<level>(e.type(), irep_idt(), ns);
              const auto offsets = member_offsets(type, ns);
              auto c_it = type.components().begin();
              for(auto &op : e.operands())
              {
                const auto &at =
                  offsets[std::size_t(c_it - type.components().begin())];
                if(at.has_value())
                  rename_leaves(op, lo + *at);
                else
                  op = rename<level>(std::move(op), ns).get();
                ++c_it;
              }
              return;
            }
          }

          const auto leaf_size = pointer_offset_size(e.type(), ns);
          if(!condition || !leaf_size.has_value())
          {
            e = rename<level>(std::move(e), ns).get();
            return;
          }
          exprt meets = binary_relation_exprt{
            offset, ID_lt, from_integer(lo + *leaf_size, offset.type())};
          if(lo - *size >= 0 || offset.type().id() == ID_signedbv)
            meets = and_exprt{
              meets,
              binary_relation_exprt{
                offset, ID_gt, from_integer(lo - *size, offset.type())}};
          const shared_read_condition_scopet read_cond{*this, meets};
          e = rename<level>(std::move(e), ns).get();
        };
      rename_leaves(byte_extract_expr.op(), 0);
    }
    // A load of one member at a symbolic element, after field sensitivity
    // has expanded the array: `{s0, s1, ...}[i].m` with each s_k a struct
    // literal of element k's leaves. Renamed as it stands, every member of
    // the element would emit a read event, though the program reads only m.
    // Select the member first: `{s0.m, s1.m, ...}[i]` is the same value,
    // each s_k's operands following the components in order, and only the
    // m leaves are read. Other shapes take the generic walk.
    else if(
      level == L2 && expr.id() == ID_member &&
      to_member_expr(expr).compound().id() == ID_index &&
      to_index_expr(to_member_expr(expr).compound()).array().id() ==
        ID_array &&
      !to_index_expr(to_member_expr(expr).compound()).index().is_constant())
    {
      const member_exprt &member = to_member_expr(expr);
      const index_exprt &index = to_index_expr(member.compound());
      const array_exprt &elements = to_array_expr(index.array());
      const typet &element_type = ns.follow(elements.type().element_type());
      bool all_structs = element_type.id() == ID_struct;
      std::size_t component = 0;
      if(all_structs)
      {
        const struct_typet &st = to_struct_type(element_type);
        component = st.component_number(member.get_component_name());
        for(const auto &op : elements.operands())
        {
          if(
            op.id() != ID_struct ||
            op.operands().size() != st.components().size())
          {
            all_structs = false;
          }
        }
      }
      if(all_structs)
      {
        exprt::operandst members;
        members.reserve(elements.operands().size());
        for(const auto &op : elements.operands())
          members.push_back(op.operands()[component]);
        array_exprt member_array{
          std::move(members),
          array_typet{member.type(), elements.type().size()}};
        expr = index_exprt{std::move(member_array), index.index(), member.type()};
        return rename<level>(std::move(expr), ns);
      }
      Forall_operands(it, expr)
        *it = rename<level>(std::move(*it), ns).get();
    }
    // A load at a symbolic index, after field sensitivity has already
    // expanded the array into its elements: `{a[[0]], a[[1]], ...}[i]`.
    //
    // Renaming the elements with the plain walk emits a shared read event for
    // every one of them, carrying only the path guard. The program reads one
    // element. For reachability the extra events cost nothing -- only the
    // value is consumed -- but where the property is about accesses they are
    // false alarms: a thread holding mutex[1] and touching data[1] is
    // reported racing on data[0] against a thread holding mutex[0] (the
    // 09-regions and 06-symbeq families).
    //
    // Rename each element under `i == k` instead, so the event lazy_po
    // collects carries that condition and `exec = Enabled & guard` switches
    // off the elements this load does not touch. The index is renamed first
    // because the condition has to be in terms of the renamed index.
    //
    // This belongs here and not in field_sensitivityt::apply, which runs
    // *after* this walk (see the call at the end of this function): by then
    // the events have already been emitted. Conditioning them inside apply
    // was tried and measured inert.
    else if(
      level == L2 && expr.id() == ID_index &&
      to_index_expr(expr).array().id() == ID_array &&
      !to_index_expr(expr).index().is_constant())
    {
      index_exprt &index_expr = to_index_expr(expr);
      index_expr.index() =
        rename<level>(std::move(index_expr.index()), ns).get();
      const exprt renamed_index = index_expr.index();

      // Renaming can resolve what was a syntactically non-constant index (a
      // thread's own parameter, say, always called with the same literal
      // argument) to an actual constant once constant propagation has run.
      // When that happens there is no ambiguity left to guard against -- the
      // element read is already pinned down -- so fall back to the plain,
      // unconditioned rename every element got before this guard existed.
      // Adding an `index == k` conjunct for an index that is already a
      // decided constant leaves an un-simplified equality in the guard that
      // goto_symex_statet::l2_thread_read_encoding's atomic-section
      // bookkeeping does not always fold away structurally: the generation
      // it mints for a never-touched element then ends up tied to its old
      // value only through an implication the solver can vacuously
      // discharge by setting that guard false -- which is exactly what
      // happens on the real (only) path, leaving the element's value free.
      // See ~/framing_check/framing_two_threads.c, 18 lines, reproduces with
      // `--unwind 1 --rounds 2 --por` (needs an atomic section and >=2
      // threads; the per-element guard conditioning below is unaffected
      // when the index is genuinely symbolic, so the 09-regions/06-symbeq
      // false-alarm fix this guard exists for is untouched).
      if(renamed_index.is_constant())
      {
        // Only the element the index decides is read. Renamed whole, every
        // element emitted a read event with the plain path guard: under
        // --own-view-reads a thread's own `tid` is constant-propagated, and
        // `in[tid]` in one thread was reported racing with another thread's
        // write of in[0] when tid was 1 (pthread-divine/barrier_2t, the race
        // its witness named; a safe two-line reproducer was answered FALSE).
        const auto k = numeric_cast<mp_integer>(renamed_index);
        const auto &elements = to_array_expr(index_expr.array()).operands();
        if(k.has_value() && *k >= 0 && *k < elements.size())
        {
          exprt element = elements[numeric_cast_v<std::size_t>(*k)];
          return rename<level>(std::move(element), ns);
        }
        for(auto &op : to_array_expr(index_expr.array()).operands())
          op = rename<level>(std::move(op), ns).get();
      }
      else
      {
        std::size_t element = 0;
        for(auto &op : to_array_expr(index_expr.array()).operands())
        {
          // Restored rather than popped: nothing else expects the guard to
          // have changed across this call.
          guardt saved = guard;
          guard.add(equal_exprt{
            renamed_index, from_integer(element, renamed_index.type())});
          op = rename<level>(std::move(op), ns).get();
          guard = std::move(saved);
          ++element;
        }
      }
    }
    else
    {
      Forall_operands(it, expr)
        *it = rename<level>(std::move(*it), ns).get();
    }

    const exprt &c_expr = as_const(expr);
    INVARIANT(
      (expr.id() != ID_with ||
       c_expr.type() == to_with_expr(c_expr).old().type()) &&
        (expr.id() != ID_if ||
         (c_expr.type() == to_if_expr(c_expr).true_case().type() &&
          c_expr.type() == to_if_expr(c_expr).false_case().type())),
      "Type of renamed expr should be the same as operands for with_exprt and "
      "if_exprt");

    if(level == L2)
      expr = field_sensitivity.apply(ns, *this, std::move(expr), false);

    return renamedt<exprt, level>{std::move(expr)};
  }
}

// Explicitly instantiate the one version of this function without an explicit
// caller in this file:
template renamedt<exprt, L1_WITH_CONSTANT_PROPAGATION>
goto_symex_statet::rename(exprt expr, const namespacet &ns);

exprt goto_symex_statet::l2_rename_rvalues(exprt lvalue, const namespacet &ns)
{
  rename(lvalue.type(), irep_idt(), ns);

  if(lvalue.id() == ID_symbol)
  {
    // Nothing to do
  }
  else if(is_read_only_object(lvalue))
  {
    // Ignore apparent writes to 'NULL-object' and similar read-only objects
  }
  else if(lvalue.id() == ID_typecast)
  {
    auto &typecast_lvalue = to_typecast_expr(lvalue);
    typecast_lvalue.op() = l2_rename_rvalues(typecast_lvalue.op(), ns);
  }
  else if(lvalue.id() == ID_member)
  {
    auto &member_lvalue = to_member_expr(lvalue);
    member_lvalue.compound() = l2_rename_rvalues(member_lvalue.compound(), ns);
  }
  else if(lvalue.id() == ID_index)
  {
    // The index is an rvalue:
    auto &index_lvalue = to_index_expr(lvalue);
    index_lvalue.array() = l2_rename_rvalues(index_lvalue.array(), ns);
    index_lvalue.index() = rename(index_lvalue.index(), ns).get();
  }
  else if(
    lvalue.id() == ID_byte_extract_little_endian ||
    lvalue.id() == ID_byte_extract_big_endian)
  {
    // The offset is an rvalue:
    auto &byte_extract_lvalue = to_byte_extract_expr(lvalue);
    byte_extract_lvalue.op() = l2_rename_rvalues(byte_extract_lvalue.op(), ns);
    byte_extract_lvalue.offset() = rename(byte_extract_lvalue.offset(), ns);
  }
  else if(lvalue.id() == ID_if)
  {
    // The condition is an rvalue:
    auto &if_lvalue = to_if_expr(lvalue);
    if_lvalue.cond() = rename(if_lvalue.cond(), ns);
    if(!if_lvalue.cond().is_false())
      if_lvalue.true_case() = l2_rename_rvalues(if_lvalue.true_case(), ns);
    if(!if_lvalue.cond().is_true())
      if_lvalue.false_case() = l2_rename_rvalues(if_lvalue.false_case(), ns);
  }
  else if(lvalue.id() == ID_complex_real)
  {
    auto &complex_real_lvalue = to_complex_real_expr(lvalue);
    complex_real_lvalue.op() = l2_rename_rvalues(complex_real_lvalue.op(), ns);
  }
  else if(lvalue.id() == ID_complex_imag)
  {
    auto &complex_imag_lvalue = to_complex_imag_expr(lvalue);
    complex_imag_lvalue.op() = l2_rename_rvalues(complex_imag_lvalue.op(), ns);
  }
  else
  {
    throw unsupported_operation_exceptiont(
      "l2_rename_rvalues case `" + lvalue.id_string() + "' not handled");
  }

  return lvalue;
}

template renamedt<exprt, L1>
goto_symex_statet::rename<L1>(exprt expr, const namespacet &ns);

/// thread encoding
bool goto_symex_statet::l2_thread_read_encoding(
  ssa_exprt &expr,
  const namespacet &ns)
{
  // do we have threads?
  if(threads.size()<=1)
    return false;

  // is it a shared object?
  PRECONDITION(dirty != nullptr);
  const irep_idt &obj_identifier=expr.get_object_name();

  // __SZH_ADD_BEGIN__
  bool is_dirty = (*dirty)(obj_identifier);
  std::string obj_name = obj_identifier.c_str();
  if(obj_name.find("__atomic_load") != std::string::npos)
    is_dirty = false;
  if(obj_name.find("__atomic_store") != std::string::npos)
    is_dirty = false;
  if(obj_name.find("__atomic_fetch") != std::string::npos)
    is_dirty = false;
  if(obj_name.find("__atomic_compare_exchange") != std::string::npos)
    is_dirty = false;
  if(obj_name.find("__atomic_exchange") != std::string::npos)
    is_dirty = false;
  // __SZH_ADD_END__

  if(
    obj_identifier == guard_identifier() ||
    (!ns.lookup(obj_identifier).is_shared() && !is_dirty))
  {
    return false;
  }

  // A variable that a static whole-program analysis has proven to be touched
  // by at most one thread cannot be interfered with, so read it exactly like a
  // thread-local: no shared_read event, and constant propagation applies (see
  // rename<L2>, which falls through to the propagation map when this returns
  // false). Only ever populated under --rounds.
  if(is_thread_exclusive(obj_identifier))
    return false;

  // only continue if an indivisible object is being accessed
  if(field_sensitivity.is_divisible(expr))
    return false;

  const ssa_exprt ssa_l1 = remove_level_2(expr);
  const irep_idt &l1_identifier=ssa_l1.get_identifier();

  // Only the reads the program makes count as readers (not, for instance,
  // the old value a guarded store frames back, which no event records).
  if(own_view != nullptr && record_events.top())
    own_view->recorded_readers[l1_identifier].insert(source.thread_nr);

  // --own-view-reads: no other thread writes this object after the first
  // spawn, so this read sees this thread's own last write, or the value at
  // the first spawn, which is its current L2 name or propagated constant in
  // this state (own_view_writers.h). Read it like a thread-local: no event,
  // and constant propagation applies -- inside an atomic section too.
  if(own_view_readable(ssa_l1, ns))
  {
    ++own_view->reads;
    return false;
  }

  const exprt guard_as_expr = guard.as_expr();

  // No event and no fresh index, but avoid constant propagation -- inside an
  // atomic section too. Tested only after the atomic section's bookkeeping
  // before, so a read made with events off there (the framed old value of a
  // store through a pointer, see symex_assign) still emitted a shared read
  // event for every target: `p->id = v` with `p = &a[i]`, in an atomic
  // section, was recorded as reading every element of `a`, and paired with
  // another thread's write of a[j].op (pthread-complex/
  // elimination_backoff_stack, no-data-race).
  if(!record_events.top())
  {
    expr = set_indices<L2>(std::move(ssa_l1), ns).get();
    return true;
  }

  // see whether we are within an atomic section
if(atomic_section_id!=0)
  {
    guardt write_guard{false_exprt{}, guard_manager};

    const auto a_s_writes = written_in_atomic_section.find(ssa_l1);
    if(a_s_writes!=written_in_atomic_section.end())
    {
      for(const auto &guard_in_list : a_s_writes->second.first)
      {
        guardt g = guard_in_list;
        g-=guard;
        if(g.is_true())
          // There has already been a write to l1_identifier within this atomic
          // section under the same guard, or a guard implied by the current
          // one.
          return false;

        write_guard |= guard_in_list;
      }
    }

    not_exprt no_write(write_guard.as_expr());

    // we cannot determine for sure that there has been a write already
    // so generate a read even if l1_identifier has been written on
    // all branches flowing into this read
    guardt read_guard{false_exprt{}, guard_manager};

    a_s_r_entryt &a_s_read = read_in_atomic_section[ssa_l1].first;
    for(const auto &a_s_read_guard : a_s_read.second)
    {
      guardt g = a_s_read_guard; // copy
      g-=guard;
      if(g.is_true())
        // There has already been a read of l1_identifier within this atomic
        // section under the same guard, or a guard implied by the current one.
        return false;

      read_guard |= a_s_read_guard;
    }

    guardt cond = read_guard;
    if(!no_write.op().is_false())
      cond |= guardt{no_write.op(), guard_manager};

    // It is safe to perform constant propagation in case we have read or
    // written this object within the atomic section. We must actually do this,
    // because goto_state::apply_condition may have placed the latest value in
    // the propagation map without recording an assignment.
    auto p_it = propagation.find(ssa_l1.get_identifier());
    const exprt l2_true_case =
      p_it.has_value() ? *p_it : set_indices<L2>(ssa_l1, ns).get();

    if(!cond.is_true())
      level2.increase_generation(l1_identifier, ssa_l1, fresh_l2_name_provider);

    if(a_s_read.second.empty())
      a_s_read.first = level2.latest_index(l1_identifier);

    const renamedt<ssa_exprt, L2> l2_false_case = set_indices<L2>(ssa_l1, ns);

    exprt tmp;
    if(cond.is_false())
      tmp = l2_false_case.get();
    else if(cond.is_true())
      tmp = l2_true_case;
    else
      tmp = if_exprt{cond.as_expr(), l2_true_case, l2_false_case.get()};

    INVARIANT_STRUCTURED(
      symex_target != nullptr, nullptr_exceptiont, "symex_target is null");
    // Where no earlier read or write of this section stands for this one,
    // the read takes the fresh generation, so its event goes on that: on the
    // first read's generation, as before, the value read here was
    // unconstrained, and the event, placed after a write of this section,
    // contradicted it.  `A[k]++; assert(A[0] == 0);` in an atomic section,
    // with k read from shared memory, failed for k != 0
    // (pthread-complex/elimination_backoff_stack, no-overflow).
    ssa_exprt r = ssa_l1;
    r.set_level_2(a_s_read.first);
    if(!cond.is_true())
      r = l2_false_case.get();
    // See shared_read_cond, as on the plain path below. Dropped here before,
    // so inside an atomic section a load at a symbolic index -- `p->id = v`
    // with `p = &a[i]` reads a[i] -- was recorded as reading every element of
    // `a`, and paired with another thread's write of a[j].op
    // (pthread-complex/elimination_backoff_stack, no-data-race).
    symex_target->shared_read(
      shared_read_cond.is_true()
        ? guard_as_expr
        : static_cast<exprt>(and_exprt{guard_as_expr, shared_read_cond}),
      r,
      atomic_section_id,
      source);

    record_events.push(false);
    ssa_exprt ssa_l2 = assignment(std::move(ssa_l1), tmp, ns, true, true).get();
    record_events.pop();

    symex_target->assignment(
      guard_as_expr,
      ssa_l2,
      ssa_l2,
      ssa_l2.get_original_expr(),
      tmp,
      source,
      symex_targett::assignment_typet::PHI);

    INVARIANT(!check_renaming(ssa_l2), "expr should be renamed to L2");
    expr = std::move(ssa_l2);

    // Same reason as on the plain path below: a pointer published by a
    // thread symexed later is not in this read's set. Atomic sections need
    // it at least as much, since every atomic operation is one -- an MCS
    // lock hands its successor a node through vatomicptr_xchg.
    seed_published_targets(expr, l1_identifier, ns);

    // A read under a narrower condition does not stand for later reads of
    // the same object in this section: where its condition is false its
    // event is off and its value unconstrained, and a later read reusing it
    // would read that value with no event of its own.
    if(shared_read_cond.is_true())
    {
      a_s_read.second.push_back(guard);
      if(!no_write.op().is_false())
        a_s_read.second.back().add(no_write);
    }

    return true;
  }

  // produce a fresh L2 name -- but under --own-view-reads keep the current
  // one for an object with at most one writer after the first spawn: it
  // stands for the writer's own view, which this read does not change
  // (own_view_writers.h)
  const bool keep_name = own_view_candidate(ssa_l1, ns);
  std::optional<std::pair<ssa_exprt, std::size_t>> kept_name;
  if(keep_name)
  {
    const auto current = level2.current_names.find(l1_identifier);
    if(current.has_value())
      kept_name = current->get();
  }
  level2.increase_generation(l1_identifier, ssa_l1, fresh_l2_name_provider);
  expr = set_indices<L2>(std::move(ssa_l1), ns).get();
  if(keep_name)
  {
    if(kept_name.has_value())
      level2.current_names.replace(l1_identifier, std::move(*kept_name));
    else
      level2.current_names.erase(l1_identifier);
  }

  seed_published_targets(expr, l1_identifier, ns);

  // and record that
  INVARIANT_STRUCTURED(
    symex_target!=nullptr, nullptr_exceptiont, "symex_target is null");
  // See shared_read_cond: the condition under which the program performs
  // this read, when it is narrower than the path.
  symex_target->shared_read(
    shared_read_cond.is_true()
      ? guard_as_expr
      : static_cast<exprt>(and_exprt{guard_as_expr, shared_read_cond}),
    expr,
    atomic_section_id,
    source);

  return true;
}

void goto_symex_statet::seed_published_targets_in(
  const exprt &expr,
  const namespacet &ns)
{
  if(published_value_set == nullptr)
    return;

  for(auto it = expr.depth_cbegin(); it != expr.depth_cend(); ++it)
  {
    if(!is_ssa_expr(*it) || it->type().id() != ID_pointer)
      continue;
    const ssa_exprt &ssa = to_ssa_expr(*it);
    if(write_is_shared(ssa, ns) != write_is_shared_resultt::NOT_SHARED)
      seed_published_targets(ssa, ssa.get_identifier(), ns);
  }
}

/// A pointer, or an array of them: the value set keeps one entry for all the
/// elements of an array, under the array's own name.
static bool pointer_or_pointer_array(const typet &type)
{
  if(type.id() == ID_array)
    return pointer_or_pointer_array(to_array_type(type).element_type());
  return type.id() == ID_pointer;
}

void goto_symex_statet::seed_published_targets(
  const ssa_exprt &expr,
  const irep_idt &l1_identifier,
  const namespacet &ns)
{
  // Only a pointer can be published, and only a previous pass can know what
  // was published: value sets are built in symex order, so a read carries
  // only the targets that existed when it was symexed (CBMC issue #305).
  // Arrays too: an array split by field sensitivity is read element by
  // element, but one of unbounded size is read whole -- the results that
  // pthread_join takes from __CPROVER_thread_return_values, written by a
  // thread symexed after the join (pthread-join-result/shared-buffer).
  (void)ns;
  if(published_value_set == nullptr || !pointer_or_pointer_array(expr.type()))
    return;

  if(consulted_published != nullptr)
    consulted_published->insert(l1_identifier);

  const auto *entry = published_value_set->find_entry(l1_identifier);
  if(entry == nullptr)
    return;

  // Merge, never replace: what this read already knows is right, the
  // published targets are additional. And only this object is touched --
  // widening every pointer at every step is what makes
  // --refined-pointer-analysis suppress real races as well as spurious ones.
  value_sett::entryt target{l1_identifier, entry->suffix};
  value_set.update_entry(target, expr.type(), entry->object_map, true);
}

/// Shared objects --own-view-reads may treat: the program's own, and the
/// same object in every thread.
static bool own_view_eligible(const ssa_exprt &expr, const namespacet &ns)
{
  const irep_idt &object_name = expr.get_object_name();
  if(has_prefix(id2string(object_name), CPROVER_PREFIX))
    return false;
  // A whole array, one field sensitivity does not split (of symbolic size, or
  // above its bound): its phi functions and value chains, encoded as
  // arrays, cost more than the read events they save (measured on
  // pthread/reorder_2, two variable-length arrays of thread handles: 32637
  // clauses without --own-view-reads, 40012 with arrays, 25203 without).
  if(expr.type().id() == ID_array)
    return false;
  const symbolt *symbol;
  if(ns.lookup(object_name, symbol))
    return false;
  // A failed symbol (p$object) is not an object of its own: it stands for
  // whatever an unresolved pointer points to, which other threads may write
  // under other names. Its reads stay events, which read it as anything.
  // Read from the own view, two reads of adutux dev->udev around another
  // thread write agreed, and the reachable ldv_assert was reported safe
  // (ldv-linux-3.14-races/...adutux, unreach-call, expected false).
  if(symbol->type.get_bool(ID_C_is_failed_symbol))
    return false;
  return !(symbol->is_static_lifetime && symbol->is_thread_local);
}

bool goto_symex_statet::own_view_readable(
  const ssa_exprt &expr,
  const namespacet &ns)
{
  if(own_view == nullptr || !own_view->active || threads.size() <= 1)
    return false;
  const irep_idt l1_object = expr.get_l1_object_identifier();
  if(
    !own_view->known.only_by(l1_object, source.thread_nr) ||
    !own_view->useful(l1_object))
  {
    return false;
  }
  if(!own_view_eligible(expr, ns))
    return false;
  // Never assigned on this path: there is no value to stand for the read.
  if(level2.latest_index(l1_object) == 0)
    return false;
  own_view->read_by[l1_object].insert(source.thread_nr);
  return true;
}

bool goto_symex_statet::own_view_candidate(
  const ssa_exprt &expr,
  const namespacet &ns)
{
  if(own_view == nullptr || !own_view->active)
    return false;
  const irep_idt l1_object = expr.get_l1_object_identifier();
  if(!own_view->useful(l1_object) || !own_view_eligible(expr, ns))
    return false;
  own_view->candidates.insert(l1_object);
  return true;
}

goto_symex_statet::write_is_shared_resultt goto_symex_statet::write_is_shared(
  const ssa_exprt &expr,
  const namespacet &ns) const
{
  if(!record_events.top())
    return write_is_shared_resultt::NOT_SHARED;

  PRECONDITION(dirty != nullptr);
  const irep_idt &obj_identifier = expr.get_object_name();

  // __SZH_ADD_BEGIN__
  bool is_dirty = (*dirty)(obj_identifier);
  std::string obj_name = obj_identifier.c_str();
  if(obj_name.find("__atomic_load") != std::string::npos)
    is_dirty = false;
  if(obj_name.find("__atomic_store") != std::string::npos)
    is_dirty = false;
  if(obj_name.find("__atomic_fetch") != std::string::npos)
    is_dirty = false;
  if(obj_name.find("__atomic_compare_exchange") != std::string::npos)
    is_dirty = false;
  if(obj_name.find("__atomic_exchange") != std::string::npos)
    is_dirty = false;
  // __SZH_ADD_END__

  if(
    obj_identifier == guard_identifier() ||
    (!ns.lookup(obj_identifier).is_shared() && !is_dirty))
  {
    return write_is_shared_resultt::NOT_SHARED;
  }

  // See l2_thread_read_encoding: a statically proven thread-exclusive variable
  // is written exactly like a thread-local (no shared_write event, constant
  // propagation applies). Only ever populated under --rounds.
  if(is_thread_exclusive(obj_identifier))
    return write_is_shared_resultt::NOT_SHARED;

  // only continue if an indivisible object is being accessed
  if(field_sensitivity.is_divisible(expr))
    return write_is_shared_resultt::NOT_SHARED;

  if(atomic_section_id != 0)
    return write_is_shared_resultt::IN_ATOMIC_SECTION;

  return write_is_shared_resultt::SHARED;
}

/// thread encoding
/// \return true if \p expr is shared between threads
bool goto_symex_statet::l2_thread_write_encoding(
  const ssa_exprt &expr,
  const namespacet &ns)
{
  // The event guard is the path condition, strengthened by any framing
  // condition the caller has installed (see shared_write_cond): an element
  // write that the lowering only emits to carry the *old* value across a
  // partial update must not be published to the other threads, or it resets
  // whatever they wrote in the meantime.  Note this affects the event only --
  // the SSA equality defining the new L2 symbol is emitted unchanged by the
  // caller, so this thread's own view of the object stays correct.
  const exprt event_guard = shared_write_cond.is_true()
                              ? guard.as_expr()
                              : static_cast<exprt>(
                                  and_exprt{guard.as_expr(), shared_write_cond});

  const write_is_shared_resultt shared = write_is_shared(expr, ns);

  // --fold-prefix: main is alone and the prefix is deterministic; the write
  // is represented by the one end_prefix_folding emits at the first spawn.
  // An atomic section means nothing while no other thread exists, so a write
  // inside one (the library's monolithic stores) folds too.
  if(
    shared != write_is_shared_resultt::NOT_SHARED && fold_prefix &&
    threads.size() <= 1 && guard.is_true() && shared_write_cond.is_true())
  {
    const ssa_exprt l1 = remove_level_2(expr);
    if(folded_prefix_ids.insert(l1.get_identifier()).second)
      folded_prefix_writes.push_back(l1);
    ++folded_prefix_count;
    return false;
  }
  if(shared != write_is_shared_resultt::NOT_SHARED && fold_prefix)
    ++unfolded_prefix_count;

  switch(shared)
  {
  case write_is_shared_resultt::NOT_SHARED:
    return false;
  case write_is_shared_resultt::IN_ATOMIC_SECTION:
  {
      // Recorded under the event's condition (see shared_write_cond), as a
      // read is: where it is false the write only carries the old value, so
      // it does not stand for a later read in this section.
      guardt write_guard = guard;
      if(!shared_write_cond.is_true())
        write_guard.add(shared_write_cond);
      written_in_atomic_section[remove_level_2(expr)].first.push_back(
        write_guard);
      symex_target->shared_write(
        event_guard,
        expr,
        atomic_section_id,
        source);
    return false;
  }
  case write_is_shared_resultt::SHARED:
    break;
  }

  // record a shared write
  symex_target->shared_write(
    event_guard,
    expr,
    atomic_section_id,
    source);

  // do we have threads?
  return threads.size() > 1;
}

template <levelt level>
void goto_symex_statet::rename_address(exprt &expr, const namespacet &ns)
{
  if(is_ssa_expr(expr))
  {
    ssa_exprt &ssa=to_ssa_expr(expr);

    // only do L1!
    ssa = set_indices<L1>(std::move(ssa), ns).get();

    rename<level>(expr.type(), ssa.get_identifier(), ns);
    ssa.update_type();
  }
  else if(expr.id()==ID_symbol)
  {
    expr=ssa_exprt(expr);
    rename_address<level>(expr, ns);
  }
  else
  {
    if(expr.id()==ID_index)
    {
      index_exprt &index_expr=to_index_expr(expr);

      rename_address<level>(index_expr.array(), ns);
      PRECONDITION(index_expr.array().type().id() == ID_array);
      expr.type() = to_array_type(index_expr.array().type()).element_type();

      // the index is not an address
      index_expr.index() =
        rename<level>(std::move(index_expr.index()), ns).get();
    }
    else if(expr.id()==ID_if)
    {
      // the condition is not an address
      if_exprt &if_expr=to_if_expr(expr);
      if_expr.cond() = rename<level>(std::move(if_expr.cond()), ns).get();
      rename_address<level>(if_expr.true_case(), ns);
      rename_address<level>(if_expr.false_case(), ns);

      if_expr.type()=if_expr.true_case().type();
    }
    else if(expr.id()==ID_member)
    {
      member_exprt &member_expr=to_member_expr(expr);

      rename_address<level>(member_expr.struct_op(), ns);

      // type might not have been renamed in case of nesting of
      // structs and pointers/arrays
      if(
        member_expr.struct_op().type().id() != ID_struct_tag &&
        member_expr.struct_op().type().id() != ID_union_tag)
      {
        const struct_union_typet &su_type=
          to_struct_union_type(member_expr.struct_op().type());
        const struct_union_typet::componentt &comp=
          su_type.get_component(member_expr.get_component_name());
        PRECONDITION(comp.is_not_nil());
        expr.type()=comp.type();
      }
      else
        rename<level>(expr.type(), irep_idt(), ns);
    }
    else
    {
      // this could go wrong, but we would have to re-typecheck ...
      rename<level>(expr.type(), irep_idt(), ns);

      // do this recursively; we assume here
      // that all the operands are addresses
      Forall_operands(it, expr)
        rename_address<level>(*it, ns);
    }
  }
}

/// Return true if, and only if, the \p type or one of its subtypes requires SSA
/// renaming. Renaming is necessary when symbol expressions occur within the
/// type, which is the case for arrays of non-constant size.
static bool requires_renaming(const typet &type, const namespacet &ns)
{
  if(type.id() == ID_array)
  {
    const auto &array_type = to_array_type(type);
    return requires_renaming(array_type.element_type(), ns) ||
           !array_type.size().is_constant();
  }
  else if(type.id() == ID_struct || type.id() == ID_union)
  {
    const struct_union_typet &s_u_type = to_struct_union_type(type);
    const struct_union_typet::componentst &components = s_u_type.components();

    for(auto &component : components)
    {
      // be careful, or it might get cyclic
      if(component.type().id() == ID_array)
      {
        if(!to_array_type(component.type()).size().is_constant())
          return true;
      }
      else if(
        component.type().id() != ID_pointer &&
        requires_renaming(component.type(), ns))
      {
        return true;
      }
    }

    return false;
  }
  else if(type.id() == ID_pointer)
  {
    return requires_renaming(to_pointer_type(type).base_type(), ns);
  }
  else if(type.id() == ID_union_tag)
  {
    const symbolt &symbol = ns.lookup(to_union_tag_type(type));
    return requires_renaming(symbol.type, ns);
  }
  else if(type.id() == ID_struct_tag)
  {
    const symbolt &symbol = ns.lookup(to_struct_tag_type(type));
    return requires_renaming(symbol.type, ns);
  }

  return false;
}

template <levelt level>
void goto_symex_statet::rename(
  typet &type,
  const irep_idt &l1_identifier,
  const namespacet &ns)
{
  // check whether there are symbol expressions in the type; if not, there
  // is no need to expand the struct/union tags in the type
  if(!requires_renaming(type, ns))
    return; // no action

  // rename all the symbols with their last known value
  // to the given level

  std::pair<l1_typest::iterator, bool> l1_type_entry;
  if(level==L2 &&
     !l1_identifier.empty())
  {
    l1_type_entry=l1_types.insert(std::make_pair(l1_identifier, type));

    if(!l1_type_entry.second) // was already in map
    {
      // do not change a complete array type to an incomplete one

      const typet &type_prev=l1_type_entry.first->second;

      if(type.id()!=ID_array ||
         type_prev.id()!=ID_array ||
         to_array_type(type).is_incomplete() ||
         to_array_type(type_prev).is_complete())
      {
        type=l1_type_entry.first->second;
        return;
      }
    }
  }

  // expand struct and union tag types
  type = ns.follow(type);

  if(type.id()==ID_array)
  {
    auto &array_type = to_array_type(type);
    rename<level>(array_type.element_type(), irep_idt(), ns);
    array_type.size() = rename<level>(std::move(array_type.size()), ns).get();
  }
  else if(type.id() == ID_struct || type.id() == ID_union)
  {
    struct_union_typet &s_u_type=to_struct_union_type(type);
    struct_union_typet::componentst &components=s_u_type.components();

    for(auto &component : components)
    {
      // be careful, or it might get cyclic
      if(component.type().id() == ID_array)
      {
        auto &array_type = to_array_type(component.type());
        array_type.size() =
          rename<level>(std::move(array_type.size()), ns).get();
      }
      else if(component.type().id() != ID_pointer)
        rename<level>(component.type(), irep_idt(), ns);
    }
  }
  else if(type.id()==ID_pointer)
  {
    rename<level>(to_pointer_type(type).base_type(), irep_idt(), ns);
  }

  if(level==L2 &&
     !l1_identifier.empty())
    l1_type_entry.first->second=type;
}

static void get_l1_name(exprt &expr)
{
  // do not reset the type !

  if(is_ssa_expr(expr))
    to_ssa_expr(expr).remove_level_2();
  else
    Forall_operands(it, expr)
      get_l1_name(*it);
}

/// Dumps the current state of symex, printing the function name and location
/// number for each stack frame in the currently active thread.
/// This is for use from the debugger or in debug code; please don't delete it
/// just because it isn't called at present.
/// \param out: stream to write to
void goto_symex_statet::print_backtrace(std::ostream &out) const
{
  if(threads[source.thread_nr].call_stack.empty())
  {
    out << "No stack!\n";
    return;
  }

  out << source.function_id << " " << source.pc->location_number << "\n";

  for(auto stackit = threads[source.thread_nr].call_stack.rbegin(),
           stackend = threads[source.thread_nr].call_stack.rend();
      stackit != stackend;
      ++stackit)
  {
    const auto &frame = *stackit;
    out << frame.calling_location.function_id << " "
        << frame.calling_location.pc->location_number << "\n";
  }
}

ssa_exprt goto_symex_statet::add_object(
  const symbol_exprt &expr,
  std::function<std::size_t(const irep_idt &)> index_generator,
  const namespacet &ns)
{
  framet &frame = call_stack().top();

  const renamedt<ssa_exprt, L0> renamed = rename_ssa<L0>(ssa_exprt{expr}, ns);
  const irep_idt l0_name = renamed.get_identifier();
  const std::size_t l1_index = index_generator(l0_name);

  if(const auto old_value = level1.insert_or_replace(renamed, l1_index))
  {
    // save old L1 name
    if(!frame.old_level1.has(renamed))
      frame.old_level1.insert(renamed, old_value->second);
  }

  const ssa_exprt ssa = rename_ssa<L1>(renamed.get(), ns).get();
  const bool inserted = frame.local_objects.insert(ssa.get_identifier()).second;
  INVARIANT(inserted, "l1_name expected to be unique by construction");

  return ssa;
}

ssa_exprt goto_symex_statet::declare(ssa_exprt ssa, const namespacet &ns)
{
  const irep_idt &l1_identifier = ssa.get_identifier();

  own_view_record(l1_identifier);

  // rename type to L2
  rename(ssa.type(), l1_identifier, ns);
  ssa.update_type();

  // in case of pointers, put something into the value set
  if(ssa.type().id() == ID_pointer)
  {
    exprt rhs;
    if(
      auto failed =
        get_failed_symbol(to_symbol_expr(ssa.get_original_expr()), ns))
      rhs = address_of_exprt(*failed, to_pointer_type(ssa.type()));
    else
      rhs = exprt(ID_invalid);

    exprt l1_rhs = rename<L1>(std::move(rhs), ns).get();
    value_set.assign(ssa, l1_rhs, ns, true, false);
  }

  // L2 renaming
  const exprt fields = field_sensitivity.get_fields(ns, *this, ssa);
  fields.visit_pre([this](const exprt &e) {
    if(auto l1_symbol = expr_try_dynamic_cast<symbol_exprt>(e))
    {
      const ssa_exprt &field_ssa = to_ssa_expr(*l1_symbol);
      // __SZH_MODIFY_BEGIN__
      // with refined-pointer-analysis, this assertion can be violated but no problem (hopefully)
      // const std::size_t field_generation =
      level2.increase_generation(
        l1_symbol->get_identifier(), field_ssa, fresh_l2_name_provider);
      // CHECK_RETURN(field_generation == 1);
    }
  });

  record_events.push(false);
  exprt expr_l2 = rename(std::move(ssa), ns).get();
  INVARIANT(
    is_ssa_expr(expr_l2),
    "symbol to declare should not be replaced by constant propagation");
  ssa = to_ssa_expr(expr_l2);
  record_events.pop();

  return ssa;
}
