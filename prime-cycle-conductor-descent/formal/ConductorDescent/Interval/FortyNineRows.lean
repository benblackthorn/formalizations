module

public import ConductorDescent.Interval.FortyNineExtension
public import ConductorDescent.Interval.MotionFactors
import ConductorDescent.Interval.SlotCoordinates
import ConductorDescent.Interval.Normalization

/-!
# Removing the chosen slot rotations

The mark remains unrotated, so every completed slot still
sums to zero. The relaxed comparison equation places all
entries in the forty-ninth roots. If a label survives, an
actual site in the corresponding full slot detects it.
-/

public section

namespace ConductorDescent.Interval.FortyNine

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {G : Type u} {k : ℕ} {W : G → ℂ} (A : Marked k 7 (Fin 3) W)
    (z : Fin 3 → Label (7 * k))

/-- The row after division by one rotation at each unmarked slot. -/
@[expose]
noncomputable def shifted (x : G) : ℂ :=
  W x / value ((A.slots.slot x).elim 0 z)

theorem alphabet (ok : ∀ i, (49 : ℕ) • z i = (7 : ℕ) • includeLabels A.hk (A.code i)) :
    IsRow 49 (shifted A z) := by
  intro x
  change (W x / value ((A.slots.slot x).elim 0 z)) ^ 49 = 1
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (value_ne _))]
  have power : W x ^ 49 = (W x ^ 7) ^ 7 := pow_mul _ 7 7
  rw [power, ← A.at_site, ← value_pow]
  cases A.slots.slot x with
  | none => simp [value_zero]
  | some i =>
    simp only [Option.elim_some]
    rw [← value_pow, ok, ← map_nsmul, included]

theorem detect [Group G] (h : IsRow 7 (shifted A z)) (i : Fin 3) :
    (7 : ℕ) • z i = includeLabels A.hk (A.code i) := by
  let x := A.slots.place i ⟨1, one_pow _⟩
  have eq : A.slots.slot x = some i := A.slots.slot_place _ _
  have val : (W x / value ((A.slots.slot x).elim 0 z)) ^ 7 = 1 := h x
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (value_ne _)), ← A.at_site, eq] at val
  apply value_injective
  rw [value_pow, included]
  exact val.symm

theorem shifted_sum [Fintype G] : rowSum (shifted A z) = -1 := by
  let : Fintype (Phase 7) := (Set.finite_of_encard_eq_coe
    (encard_roots (by decide : 0 < 7))).fintype
  let f := completedRow (shifted A z)
  have eq (i : Option G) : f i =
      (A.slots.coord i).2.val * (A.turn (A.slots.coord i).1 /
        value ((A.slots.coord i).1.elim 0 z)) := by
    cases i with
    | none =>
      rw [A.slots.mark, A.slots.white, A.base]
      simp [f, completedRow, value_zero]
    | some x =>
      change W x / _ = A.slots.letter x * (A.turn (A.slots.slot x) / _)
      rw [A.rotated x, mul_div_assoc]
      rfl
  have total : ∑ i, f i = 0 := by
    rw [← A.slots.coord.symm.sum_comp f, Fintype.sum_prod_type]
    apply sum_eq_zero
    intro i _
    simp only [eq, Equiv.apply_symm_apply, ← sum_mul, all_roots (by decide : 1 < 7), zero_mul]
  rw [Fintype.sum_option] at total
  exact eq_neg_of_add_eq_zero_right total

end ConductorDescent.Interval.FortyNine
