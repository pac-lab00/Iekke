/*******************************************************************\

Module: Symbolic Execution

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Symbolic Execution

#ifndef CPROVER_GOTO_SYMEX_GOTO_SYMEX_STATE_H
#define CPROVER_GOTO_SYMEX_GOTO_SYMEX_STATE_H

#include <functional>
#include <memory>
#include <unordered_map>
#include <unordered_set>

#include <analyses/guard.h>

#include <util/invariant.h>
#include <util/nodiscard.h>
#include <util/ssa_expr.h>
#include <util/std_expr.h>

#include "call_stack.h"
#include "field_sensitivity.h"
#include "goto_state.h"
#include "own_view_writers.h"
#include "renaming_level.h"
#include "symex_target_equation.h"

class incremental_dirtyt;

/// \brief Central data structure: state.
///
/// The state is a persistent data structure that symex maintains as it
/// executes. As we walk over each instruction, state will be updated reflecting
/// their effects until a branch occurs (such as an if), where parts of the
/// state will be copied into a \ref goto_statet, stored in a map for later
/// reference and then merged again (via merge_goto) once it reaches a
/// control-flow graph convergence.
class goto_symex_statet final : public goto_statet
{
public:
  goto_symex_statet(
    const symex_targett::sourcet &,
    std::size_t max_field_sensitive_array_size,
    bool should_simplify,
    guard_managert &manager,
    std::function<std::size_t(const irep_idt &)> fresh_l2_name_provider);
  ~goto_symex_statet();

  /// \brief Fake "copy constructor" that initializes the `symex_target` member
  explicit goto_symex_statet(
    const goto_symex_statet &other,
    symex_target_equationt *const target)
    : goto_symex_statet(other) // NOLINT
  {
    symex_target = target;
  }

  symex_targett::sourcet source;

  /// contains symbols that are minted during symbolic execution, such as
  /// dynamically created objects etc. The names in this table are needed
  /// for error traces even after symbolic execution has finished.
  symbol_tablet symbol_table;

  // Manager is required to be able to resize the thread vector
  guard_managert &guard_manager;
  symex_target_equationt *symex_target;

  symex_level1t level1;

  /// Rewrites symbol expressions in \ref exprt, applying a suffix to each
  /// symbol reflecting its most recent version, which differs depending on
  /// which level you requested. Each level also updates its predecessors, so
  /// a L1 rename will update L1 and L0. A L2 will update L2, L1 and L0.
  ///
  /// What happens at each level:
  ///     L0. Applies a suffix giving the current thread number. (Excludes
  ///         guards, dynamic objects and anything not considered thread-local)
  ///     L1. Applies a suffix giving the current loop iteration or recursive
  ///         function invocation.
  ///     L2. Applies a suffix giving the generation of this variable.
  ///
  /// Renaming will not increment any of these values, just update the
  /// expression with them. Levels matter when reading a variable, for
  /// example: reading the value of x really means reading the particular x
  /// symbol for this thread (L0 renaming, if applicable), the most recent
  /// instance of x (L1 renaming), and the most recent write to x (L2 renaming).
  ///
  /// The above example after being renamed could look like this: 'x!0@0#42'.
  /// That states it's the 42nd generation of this variable, on the first
  /// thread, in the first frame.
  ///
  /// A full explanation of SSA (which is why we do this renaming) is in
  /// the SSA section of background-concepts.md.
  template <levelt level = L2>
  NODISCARD renamedt<exprt, level> rename(exprt expr, const namespacet &ns);

  /// Version of rename which is specialized for SSA exprt.
  /// Implementation only exists for level L0 and L1.
  template <levelt level>
  NODISCARD renamedt<ssa_exprt, level>
  rename_ssa(ssa_exprt ssa, const namespacet &ns);

  template <levelt level = L2>
  void rename(typet &type, const irep_idt &l1_identifier, const namespacet &ns);

  NODISCARD exprt l2_rename_rvalues(exprt lvalue, const namespacet &ns);

  /// \return lhs renamed to level 2
  NODISCARD renamedt<ssa_exprt, L2> assignment(
    ssa_exprt lhs,    // L0/L1
    const exprt &rhs, // L2
    const namespacet &ns,
    bool rhs_is_simplified,
    bool record_value,
    bool allow_pointer_unsoundness = false);

  field_sensitivityt field_sensitivity;

protected:
  template <levelt>
  void rename_address(exprt &expr, const namespacet &ns);

  /// Update values up to \c level.
  template <levelt level>
  NODISCARD renamedt<ssa_exprt, level>
  set_indices(ssa_exprt expr, const namespacet &ns);

  // this maps L1 names to (L2) types
  typedef std::unordered_map<irep_idt, typet> l1_typest;
  l1_typest l1_types;

public:
  // guards
  static irep_idt guard_identifier()
  {
    static irep_idt id = "goto_symex::\\guard";
    return id;
  }

  call_stackt &call_stack()
  {
    PRECONDITION(source.thread_nr < threads.size());
    return threads[source.thread_nr].call_stack;
  }

  const call_stackt &call_stack() const
  {
    PRECONDITION(source.thread_nr < threads.size());
    return threads[source.thread_nr].call_stack;
  }

  /// Instantiate the object \p expr. An instance of an object is an L1-renamed
  /// SSA expression such that its L1-index has not previously been used.
  /// \param expr: Symbol to be instantiated
  /// \param index_generator: A function to produce a new index for a given name
  /// \param ns: A namespace
  /// \return L1-renamed SSA expression
  ssa_exprt add_object(
    const symbol_exprt &expr,
    std::function<std::size_t(const irep_idt &)> index_generator,
    const namespacet &ns);

  /// Add `invalid` (or a failed symbol) to the value_set if ssa is a pointer,
  /// ensure that level2 index of symbols in fields of ssa are at 1,
  /// and rename ssa to level 2
  /// \return ssa renamed to level 2
  ssa_exprt declare(ssa_exprt ssa, const namespacet &ns);

  void print_backtrace(std::ostream &) const;

  // threads
  typedef std::pair<unsigned, std::list<guardt> > a_s_r_entryt;
  typedef std::list<guardt> a_s_w_entryt;
  std::map<ssa_exprt, std::pair<a_s_r_entryt, irep_hash>>
    read_in_atomic_section;
  std::map<ssa_exprt, std::pair<a_s_w_entryt, irep_hash>>
    written_in_atomic_section;

  struct threadt
  {
    goto_programt::const_targett pc;
    irep_idt function_id;
    guardt guard;
    call_stackt call_stack;
    std::map<irep_idt, unsigned> function_frame;
    unsigned atomic_section_id = 0;
    /// the thread that created it, and the guard of each creation
    /// (--merge-exclusive-threads)
    unsigned parent_thread_nr = 0;
    std::vector<exprt> creation_guards;
    explicit threadt(guard_managert &guard_manager)
      : guard(true_exprt(), guard_manager)
    {
    }
  };

  std::vector<threadt> threads;

  enum class write_is_shared_resultt
  {
    NOT_SHARED,
    IN_ATOMIC_SECTION,
    SHARED
  };

  bool l2_thread_read_encoding(ssa_exprt &expr, const namespacet &ns);
  bool l2_thread_write_encoding(const ssa_exprt &expr, const namespacet &ns);
  write_is_shared_resultt
  write_is_shared(const ssa_exprt &expr, const namespacet &ns) const;

  std::stack<bool> record_events;

  /// --fold-prefix (prefix_fold.h): true while main is alone and everything
  /// it computed so far is constant; shared writes then emit no event
  bool fold_prefix = false;
  /// objects (L1) whose writes were folded, in first-write order
  std::vector<ssa_exprt> folded_prefix_writes;
  std::unordered_set<irep_idt> folded_prefix_ids;
  std::size_t folded_prefix_count = 0;
  /// prefix shared writes not folded (path condition or write condition not
  /// syntactically true): they keep their events
  std::size_t unfolded_prefix_count = 0;
  /// loop iterations run in the folded prefix (no unwinding bound applies)
  unsigned exact_prefix_iterations = 0;
  /// prefix assignments whose value is not constant (kept symbolic)
  std::size_t symbolic_prefix_values = 0;
  std::string fold_prefix_report;

  /// Right-hand sides of small assignments to symbols of this thread, by L2
  /// name: what goto_symext::decide_by_path_bounds sees a guard through.
  /// SSA equalities hold on every path, so one map serves them all.
  std::unordered_map<irep_idt, exprt> small_definitions;

  /// The assumptions `guard => cond` written to the equation as they are
  /// (with one thread: then the guard is not strengthened by an assumption,
  /// and the facts are lost to the path guard when the call returns).
  std::vector<std::pair<exprt, exprt>> guarded_assumptions;

  /// Keep `lhs == rhs` in small_definitions if rhs is small, or, for a guard
  /// symbol (\p any_size), whatever its size: a guard is shared, not copied.
  void
  note_definition(const irep_idt &lhs, const exprt &rhs, bool any_size = false)
  {
    if(any_size)
    {
      small_definitions[lhs] = rhs;
      return;
    }
    std::size_t budget = 32;
    std::vector<const exprt *> todo{&rhs};
    while(!todo.empty())
    {
      const exprt *e = todo.back();
      todo.pop_back();
      if(budget-- == 0)
        return;
      for(const auto &op : e->operands())
        todo.push_back(&op);
    }
    small_definitions[lhs] = rhs;
  }

  /// Extra condition conjoined onto the guard of the shared_write events
  /// emitted by \ref l2_thread_write_encoding (and only onto those: the SSA
  /// equality defining the new L2 symbol is left alone, as are the read
  /// events).
  ///
  /// Symbolic execution lowers a *partial* update of a composite object -- an
  /// array store at a non-constant index, or a guarded assignment -- into a
  /// read of the whole object followed by a write of the whole object, with
  /// the untouched parts framed over from the read.  Field sensitivity then
  /// splits that into one assignment per element, of the shape
  ///     a[[k]] == (i == k ? new_value : a[[k]]#read)
  /// Each of those is an unconditional *shared write* of element k, so in a
  /// concurrent program a thread storing to a[i] publishes a write to *every*
  /// element, carrying the value it read at the start of the statement.  Any
  /// element another thread updated in between is silently reset to that stale
  /// value -- a lost update that exists purely as an artefact of the whole-
  /// object read-modify-write lowering, and which shows up as spurious
  /// assertion failures (including broken mutual exclusion, since a store to
  /// a[i].datum frames a[k].mutex back to its pre-lock value).
  ///
  /// Setting this to the element-selection condition makes the write event
  /// itself conditional, so a framed (no-op) element write is not visible to
  /// the other threads at all and the round-robin write chain keeps whatever
  /// value was there.  See field_sensitivityt::field_assignments_rec.
  exprt shared_write_cond = true_exprt{};

  /// RAII helper: conjoins \p cond onto \ref shared_write_cond for its
  /// lifetime.
  class shared_write_condition_scopet
  {
  public:
    shared_write_condition_scopet(goto_symex_statet &state, const exprt &cond)
      : state(state), saved(state.shared_write_cond)
    {
      if(!cond.is_true())
      {
        state.shared_write_cond = saved.is_true()
                                    ? cond
                                    : static_cast<exprt>(and_exprt{saved, cond});
      }
    }

    ~shared_write_condition_scopet()
    {
      state.shared_write_cond = saved;
    }

    shared_write_condition_scopet(const shared_write_condition_scopet &) =
      delete;
    shared_write_condition_scopet &
    operator=(const shared_write_condition_scopet &) = delete;

  private:
    goto_symex_statet &state;
    exprt saved;
  };

  /// Extra condition conjoined onto the guard of the shared_read events
  /// emitted by \ref l2_thread_read_encoding outside atomic sections -- the
  /// read-side counterpart of \ref shared_write_cond. Set to the condition
  /// under which the program performs the read: the branch condition of an
  /// `if`, or `i == k` for element k of a load at a symbolic index. It is
  /// conjoined as one binary `and`, not added to \ref guard: guardt::add
  /// flattens, so every conditioned read rebuilt the whole path condition as
  /// a new term, and the solver encoded it afresh each time.
  exprt shared_read_cond = true_exprt{};

  /// The negations of the links of the dereference chain being renamed,
  /// outermost first: its last branch is read where none of them holds.
  std::vector<exprt> chain_link_negations;

  /// The property is about accesses (--datarace). Only then does a read
  /// event recorded for an object the program does not read change the
  /// answer -- for any other property only the value read is consumed -- so
  /// conditions that only remove such events are added under it alone.
  bool datarace = false;

  /// RAII helper: conjoins \p cond onto \ref shared_read_cond for its
  /// lifetime.
  class shared_read_condition_scopet
  {
  public:
    shared_read_condition_scopet(goto_symex_statet &state, const exprt &cond)
      : state(state), saved(state.shared_read_cond)
    {
      if(!cond.is_true())
      {
        state.shared_read_cond = saved.is_true()
                                   ? cond
                                   : static_cast<exprt>(and_exprt{saved, cond});
      }
    }

    ~shared_read_condition_scopet()
    {
      state.shared_read_cond = saved;
    }

    shared_read_condition_scopet(const shared_read_condition_scopet &) = delete;
    shared_read_condition_scopet &
    operator=(const shared_read_condition_scopet &) = delete;

  private:
    goto_symex_statet &state;
    exprt saved;
  };

  const incremental_dirtyt *dirty = nullptr;

  /// Points-to targets collected for shared pointers by an earlier symex
  /// pass, or null when there was none.
  ///
  /// Value sets are built in symex order, so a pointer published by a thread
  /// symexed later than this read is not in this read's set and the
  /// dereference resolves against a stale one -- CBMC issue #305. Only a
  /// previous pass can know what is published, so where one has run, a shared
  /// read of a pointer tops up *that object's* entry from here. Set by
  /// goto_symext while \ref goto_symext::seed_value_set_from_overall is on.
  const value_sett *published_value_set = nullptr;

  /// Where set, the objects whose entry \ref seed_published_targets consulted:
  /// the only entries of \ref published_value_set a seeded pass depends on.
  std::unordered_set<irep_idt> *consulted_published = nullptr;

  /// Top up \p expr's points-to set from \ref published_value_set, for a
  /// shared read of a pointer. Does nothing otherwise.
  void seed_published_targets(
    const ssa_exprt &expr,
    const irep_idt &l1_identifier,
    const namespacet &ns);

  /// As \ref seed_published_targets, for every shared pointer that \p expr,
  /// an L1 pointer about to be dereferenced, contains. Its shared read -- and
  /// the top-up that comes with it -- happens only when the dereferenced
  /// expression is renamed to L2, after the dereference has already used the
  /// stale set.
  void seed_published_targets_in(const exprt &expr, const namespacet &ns);

  /// Shared variables that a static, whole-program analysis has proven to be
  /// accessed by at most one thread over any execution (see
  /// thread_exclusivity.h). Such a variable cannot be interfered with by any
  /// other thread, so it is treated exactly like a thread-local: its value is
  /// constant-propagated and no shared read/write event is recorded for it.
  /// This lets goto-symex fold a loop induction variable that happens to be
  /// declared at file scope, and hence stop unwinding when its guard becomes
  /// false, just as it already does for a genuine local.
  ///
  /// Null unless the lazy_po/--rounds encoding is active; the default
  /// (non---rounds) CBMC behaviour is therefore completely unaffected.
  const std::unordered_set<irep_idt> *thread_exclusive = nullptr;

  /// \return true if \p identifier is provably accessed by at most one thread
  bool is_thread_exclusive(const irep_idt &identifier) const
  {
    return thread_exclusive != nullptr &&
           thread_exclusive->find(identifier) != thread_exclusive->end();
  }

  /// --own-view-reads: what the earlier passes found written after the first
  /// spawn and by which thread, what this pass records and assumes (see
  /// own_view_writers.h). Null otherwise.
  own_view_statet *own_view = nullptr;

  /// Set around a phi function's assignment, which only names a merged
  /// value and is not recorded as a change of the object.
  bool own_view_in_phi = false;

  /// When not negative, the thread a change of an L2 name is recorded for:
  /// the copies of the locals that symex_start_thread makes for a new thread
  /// are assigned by its creator but belong to the new thread.
  int own_view_thread = -1;

  /// Record that \p l1_identifier gets a new L2 name, or loses it (see
  /// own_view_writers.h). Nothing before the first spawn.
  void own_view_record(const irep_idt &l1_identifier)
  {
    if(own_view == nullptr || own_view_in_phi || threads.size() <= 1)
      return;
    own_view->recorded.record(
      l1_identifier,
      own_view_thread >= 0 ? static_cast<unsigned>(own_view_thread)
                           : source.thread_nr);
  }

  /// \return true if \p expr, an L1 object of the program (not CBMC's own
  ///   bookkeeping, not a thread-local static), is written after the first
  ///   spawn by no thread but the current one, so this thread may read it
  ///   from its own view; recorded as an assumption of this pass
  bool own_view_readable(const ssa_exprt &expr, const namespacet &ns);

  /// \return true if \p expr, as above, is written after the first spawn by
  ///   at most one thread, so its L2 name has to stand for the value of the
  ///   writer's view (see own_view_writers.h); recorded as an assumption
  bool own_view_candidate(const ssa_exprt &expr, const namespacet &ns);

  goto_programt::const_targett saved_target;

  /// \brief This state is saved, with the PC pointing to the target of a GOTO
  bool has_saved_jump_target;

  /// \brief This state is saved, with the PC pointing to the next instruction
  /// of a GOTO
  bool has_saved_next_instruction;

  /// \brief Should the additional validation checks be run?
  bool run_validation_checks;

  unsigned total_vccs = 0;
  unsigned remaining_vccs = 0;

  /// Drops an L1 name from the local L2 map
  void drop_existing_l1_name(const irep_idt &l1_identifier)
  {
    level2.current_names.erase(l1_identifier);
  }

  /// Drops an L1 name from the local L2 map
  void drop_l1_name(const irep_idt &l1_identifier)
  {
    level2.current_names.erase_if_exists(l1_identifier);
  }

  std::function<std::size_t(const irep_idt &)> get_l2_name_provider() const
  {
    return fresh_l2_name_provider;
  }

  /// Returns true if \p lvalue is a read-only object, such as the null object
  static bool is_read_only_object(const exprt &lvalue)
  {
    // Note ID_constant can occur due to a partial write to a string constant,
    // (i.e. something like byte_extract int from "hello" offset 2), which
    // simplifies to a plain constant.
    return lvalue.id() == ID_string_constant || lvalue.id() == ID_null_object ||
           lvalue.id() == "zero_string" || lvalue.id() == "is_zero_string" ||
           lvalue.id() == "zero_string_length" || lvalue.id() == ID_constant ||
           lvalue.id() == ID_array;
  }

private:
  std::function<std::size_t(const irep_idt &)> fresh_l2_name_provider;

  /// \brief Dangerous, do not use
  ///
  /// Copying a state S1 to S2 risks S2 pointing to a deallocated
  /// symex_target_equationt if S1 (and the symex_target_equationt that its
  /// `symex_target` member points to) go out of scope. If your class has a
  /// goto_symex_statet member and needs a copy constructor, copy instances
  /// of this class using the public two-argument copy constructor
  /// constructor to ensure that the copy points to an allocated
  /// symex_target_equationt. The two-argument copy constructor uses this
  /// private copy constructor as a delegate.
  goto_symex_statet(const goto_symex_statet &other) = default;
};

#endif // CPROVER_GOTO_SYMEX_GOTO_SYMEX_STATE_H
