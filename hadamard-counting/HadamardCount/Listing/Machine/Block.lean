/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Machine.Steps

/-!
# Labelled blocks

`Placed P base code` says that the block `code` starts at instruction `base`
of `P`. A fetch within the block gives the same instruction as the corresponding
fetch from the program.
-/

public section

namespace HadamardCount.Listing.Machine

variable {P : Program} {I : ℕ → ℤ} {V : ℕ} {A : Finset ℕ}

/-! ## Labelled blocks -/

/-- The block `code` sits in the program `P` from instruction `base` on. -/
@[expose] def Placed (P : Program) (base : ℕ) (code : List Instruction) : Prop :=
  ∀ i < code.length, P[base + i]? = code[i]?

/-- A block appended to a program sits after it. -/
theorem placed_append_left (pre code : Program) : Placed (pre ++ code) pre.length code := by
  intro i hi
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- A block stays in place when more code follows the program. -/
theorem Placed.append_right {base : ℕ} {code : List Instruction} (h : Placed P base code)
    (post : Program) : Placed (P ++ post) base code := by
  intro i hi
  rw [List.getElem?_append_left (by
    have := h i hi
    rw [List.getElem?_eq_getElem hi] at this
    exact (List.getElem?_eq_some_iff.mp this).1), h i hi]

/-- Instruction `i` of a block is instruction `base + i` of the program. -/
theorem Placed.fetch {base i : ℕ} {code : List Instruction} {ins : Instruction}
    (h : Placed P base code) (hi : code[i]? = some ins) : P[base + i]? = some ins := by
  rw [h i (List.getElem?_eq_some_iff.mp hi).1, hi]

theorem Placed.head {base : ℕ} {i : Instruction} {code : List Instruction}
    (h : Placed P base (i :: code)) : P[base]? = some i := by
  simpa using h 0 (by simp)

theorem Placed.tail {base : ℕ} {i : Instruction} {code : List Instruction}
    (h : Placed P base (i :: code)) : Placed P (base + 1) code := by
  intro j hj
  rw [Nat.add_assoc, Nat.add_comm 1 j, h (j + 1) (by simpa using hj)]
  simp

end HadamardCount.Listing.Machine
