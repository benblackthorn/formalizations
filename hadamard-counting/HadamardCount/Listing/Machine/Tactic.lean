/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Machine.Steps

/-!
# Tactics for forward proofs on the machine

Each tactic takes optional simp facts in brackets, such as the contents of registers.

* `fits`: the conditions of a step lemma, that the integers an instruction involves lie in
  `[-V, V]` and that the cell it writes lies in `A`. It reads the memory through the writes
  of the block, then calls `omega`.
* `cond`: the condition of a conditional jump, true or false.
* `norm`: the normal form of the configuration after a step: every read of the memory is
  evaluated through the writes of the block. Without it the stored values embed the whole
  earlier memory and the terms grow.
* `ram_step`: one instruction without an address (an assignment, an addition, subtraction
  or multiplication, a jump, an append or an end of record): it fetches the instruction,
  picks its step lemma, closes the conditions with `fits` and `cond`, and normalizes.
  Supply `(fetch := h)` to use the fetch lemma of a labelled block.
  Loads, stores, `div` and `mod` take their step lemmas by hand, with the address or the
  result.
-/

public section

namespace HadamardCount.Listing.Machine

/-- Close the conditions of a step lemma: read the memory through the writes of the block,
unfold the integers the instruction involves and the cells it may write, then `omega`. -/
syntax "fits" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| fits [$ts,*]) => `(tactic| first
      | omega
      | (simp (disch := omega) only [inRange_cons, inRange_nil,
          Operand.ints_memory, Operand.ints_const, Operand.ints_input, Address.ints_one,
          Address.ints_two, Address.ints, Option.elim, Function.update_self,
          Function.update_of_ne, List.cons_append,
          List.nil_append, List.singleton_append, and_true, true_and, Nat.cast_ofNat,
          Operand.val_memory, Operand.val_const, Operand.val_input, Finset.mem_union,
          Finset.mem_range, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton,
          $ts,*] <;> omega))
  | `(tactic| fits) => `(tactic| fits [])

/-- After a step: put the configuration in normal form, evaluating every read of the memory
through the writes of the block with the given facts. -/
syntax "norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| norm [$ts,*]) => `(tactic| simp (disch := omega) only [Config.write,
      Operand.val_memory, Operand.val_const, Operand.val_input, Function.update_self,
      Function.update_of_ne, Function.update_idem, Address.val_one, Address.val_two,
      Address.val, Option.elim, add_zero, $ts,*])
  | `(tactic| norm) => `(tactic| norm [])

/-- Decide the condition of a jump. -/
syntax "cond" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| cond [$ts,*]) => `(tactic| first
      | rfl
      | (simp (disch := omega) only [Comparison.holds, Function.update_self,
          Function.update_of_ne, Operand.val_memory, Operand.val_const, Operand.val_input,
          decide_eq_true_eq, decide_eq_false_iff_not, $ts,*] <;> omega))
  | `(tactic| cond) => `(tactic| cond [])

/-- Run one instruction forward and normalize the next configuration. The fetch proof
can come from a labelled block. -/
syntax "ram_step" (" (" &"fetch" " := " term ")")?
  (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| ram_step (fetch := $fetch) [$ts,*]) => `(tactic| (first
      | (refine Wp.assign $fetch ?_ ?_ ?_; fits [$ts,*]; fits [$ts,*])
      | (refine Wp.compute $fetch rfl ?_ ?_ ?_; fits [$ts,*]; fits [$ts,*])
      | (refine Wp.jumpIf_pos $fetch ?_ ?_ ?_; cond [$ts,*]; fits [$ts,*])
      | (refine Wp.jumpIf_neg $fetch ?_ ?_ ?_; cond [$ts,*]; fits [$ts,*])
      | (refine Wp.jump $fetch ?_ ?_; fits [$ts,*])
      | (refine Wp.append $fetch ?_ ?_; fits [$ts,*])
      | refine Wp.endRecord $fetch ?_) <;> try norm [$ts,*])
  | `(tactic| ram_step (fetch := $fetch)) => `(tactic| ram_step (fetch := $fetch) [])
  | `(tactic| ram_step [$ts,*]) => `(tactic| ram_step (fetch := rfl) [$ts,*])
  | `(tactic| ram_step) => `(tactic| ram_step (fetch := rfl) [])

end HadamardCount.Listing.Machine
