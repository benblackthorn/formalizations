module

public import ConductorDescent.Interval.MotionCombine
import ConductorDescent.Interval.Parameters

/-!
# Removing a relative phase

If the proposed rotations have the correct pth powers, undoing them
merely permutes the colours inside each slot. The added occurrence
keeps its colour one.
-/

public section

namespace ConductorDescent.Interval.Motion

universe u v

open Boundary Finset Labels
open scoped Classical

variable {k p : ℕ} {G : Type u} {W : G → ℂ}

/-- Multiplication by z permutes the pth roots of unity within a slot. -/
noncomputable def times (hp : p ≠ 0) (z : Phase p) : Equiv.Perm (Phase p) where
  toFun w := ⟨w.val * z.val, root_mul w.2 z.2⟩
  invFun w := ⟨w.val / z.val, root_div w.2 z.2⟩
  left_inv w := Subtype.ext (mul_div_cancel_right₀ w.val (letter_ne_zero hp z.2))
  right_inv w := Subtype.ext (div_mul_cancel₀ w.val (letter_ne_zero hp z.2))

theorem times_value (hp : p ≠ 0) (z w : Phase p) :
    (times hp z w).val = w.val * z.val := by rfl

private noncomputable def each (hp : p ≠ 0) {J : Type} (z : J → Phase p) :
    Equiv.Perm (J × Phase p) where
  toFun x := (x.1, times hp (z x.1) x.2)
  invFun x := (x.1, (times hp (z x.1)).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- Remove a compatible phase while preserving the slot partition. -/
theorem base (hp : p ≠ 0) (A : Marked k p (Fin 3) W) (u : Fin 3 → Label k)
    (lift : ∀ i, p • u i = A.code i) :
    ∃ S : Slots p (Fin 3) G, S.slot = A.slots.slot ∧
      ∀ x, W x = S.letter x * value ((S.slot x).elim 0 u) := by
  have ok (i : Option (Fin 3)) : A.turn i / value (i.elim 0 u) ∈ roots p := by
    have e : p • (i.elim 0 u) = i.elim 0 A.code := by
      cases i
      · exact smul_zero _
      exact lift _
    change (A.turn i / value (i.elim 0 u)) ^ p = 1
    rw [div_pow, ← value_pow, e, A.at_slot, div_self (pow_ne_zero _
      (letter_ne_zero A.hk (A.letters _)))]
  let z := fun i => (⟨_, ok i⟩ : Phase p)
  let coord := A.slots.coord.trans (each hp z)
  have white : (coord none).2.val = 1 := by
    change (A.slots.coord none).2.val * (z (A.slots.coord none).1).val = 1
    rw [A.slots.white, A.slots.mark, one_mul]
    exact (congrArg (· / value (0 : Label k)) A.base).trans (by rw [value_zero, div_one])
  refine ⟨⟨coord, A.slots.mark, white⟩, rfl, fun x => ?_⟩
  change W x = A.slots.letter x * (A.turn (A.slots.slot x) /
    value ((A.slots.slot x).elim 0 u)) * value ((A.slots.slot x).elim 0 u)
  rw [A.rotated x, mul_assoc, div_mul_cancel₀ _ (value_ne _)]

end ConductorDescent.Interval.Motion
