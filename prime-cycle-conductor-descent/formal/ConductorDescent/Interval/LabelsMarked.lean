module

public import ConductorDescent.Interval.LabelsOrder
import ConductorDescent.Interval.Parameters

/-!
# Coordinates of a row of rotated cycles

Move the slot meeting the added occurrence to the mark. Absorb its
phase into all colour coordinates, so the phase on the mark is one.
The remaining rotations define the additive labels.
-/

public section

namespace ConductorDescent.Interval.Labels

universe u v

open Boundary Finset
open scoped Classical

variable {k p j : ℕ} {G : Type u} {J : Type v} {W : G → ℂ}

/-- The rotations are alphabet letters. The marked rotation is one. -/
structure Marked (k p : ℕ) (J : Type v) (W : G → ℂ) where
  hk : k ≠ 0
  /-- Slot and colour coordinates of the completed row. -/
  slots : Slots p J G
  /-- Rotation of each slot, normalized to one at the mark. -/
  turn : Option J → ℂ
  base : turn none = 1
  letters : IsRow k turn
  rotated : ∀ x, W x = slots.letter x * turn (slots.slot x)

namespace Marked

variable (A : Marked k p J W)

/-- A slot label is the pth power of the rotation. -/
@[expose]
noncomputable def code (i : J) : Label k :=
  read A.hk (letter_pow (j := p) (A.letters (some i)))

theorem at_slot (i : Option J) : value (i.elim 0 A.code) = A.turn i ^ p := by
  cases i
  · rw [A.base, one_pow]; exact value_zero
  · exact value_read A.hk (letter_pow (j := p) (A.letters _))

theorem at_site (x : G) : value ((A.slots.slot x).elim 0 A.code) = W x ^ p := by
  rw [A.at_slot, A.rotated, mul_pow, A.slots.alphabet, one_mul]

theorem over_prime (h : ∀ i, A.code i = 0) : IsRow p W := by
  intro x
  change W x ^ p = 1
  rw [← A.at_site]
  cases A.slots.slot x <;> simp [h, value_zero]

end Marked

private noncomputable def rotate (hp : p ≠ 0) (z : Phase p) : Equiv.Perm (Phase p) where
  toFun w := ⟨w.val / z.val, root_div w.2 z.2⟩
  invFun w := ⟨w.val * z.val, root_mul w.2 z.2⟩
  left_inv w := Subtype.ext (div_mul_cancel₀ w.val (letter_ne_zero hp z.2))
  right_inv w := Subtype.ext (mul_div_cancel_right₀ w.val (letter_ne_zero hp z.2))

theorem mark (hk : k ≠ 0) (hp : p ≠ 0) (letters : IsRow k W)
    (row : SplitsIntoCycles (j + 1) p (completedRow W)) :
    Nonempty (Marked k p (Fin j) W) := by
  obtain ⟨c, _, e, entry⟩ := row
  let i := (e.symm none).1
  let z := (e.symm none).2
  let σ := (finSuccEquiv j).trans (Equiv.swap (finSuccEquiv j i) none)
  have center : σ i = none := Equiv.swap_apply_left _ _
  have nz := letter_ne_zero hp z.2
  let coord := e.symm.trans (σ.prodCongr (rotate hp z))
  let A : Slots p (Fin j) G := ⟨coord, center, div_self nz⟩
  let r := fun t => c (σ.symm t) * z.val
  have at_index (x : Option G) :
      completedRow W x = c (e.symm x).1 * (e.symm x).2.val := by
    simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using entry (e.symm x).1 (e.symm x).2
  have base : r none = 1 := by
    unfold r
    rw [← center, σ.symm_apply_apply]
    exact (at_index none).symm
  have all : IsRow k (completedRow W) := by
    rintro (_ | x)
    · exact one_pow _
    exact letters _
  refine ⟨hk, A, r, base, fun t => ?_, fun x => ?_⟩
  · rw [show r t = _ from (entry (σ.symm t) z).symm]
    exact all _
  change W x = (e.symm (some x)).2.val / z.val *
    (c (σ.symm (σ (e.symm (some x)).1)) * z.val)
  rw [σ.symm_apply_apply, mul_left_comm, div_mul_cancel₀ _ nz]
  exact at_index (some x)

end ConductorDescent.Interval.Labels
