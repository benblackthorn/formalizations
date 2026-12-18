module

public import ConductorDescent.Interval.FibreCuts
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.FieldTheory.Finite.Basic

/-!
# A nonzero reflected profile modulo p cannot have square zero

In the group algebra of a finite abelian quotient over the prime field,
raising a sum to the pth power raises the group elements to their pth
powers. This permutes the quotient when its order is coprime to p.
Thus a reflected profile with all overlaps zero modulo p is itself
zero modulo p.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe v

open Finset MonoidAlgebra
open scoped Classical

variable {p : ℕ} {H : Type v} [CommGroup H] [Fintype H]

private theorem square_zero (pp : p.Prime) (cop : p.Coprime (Fintype.card H))
    (f : H → ZMod p) (sq0 : ∀ y, ∑ x, f x * f (x⁻¹ * y) = 0) (t : H) :
    f t = 0 := by
  let : Fact p.Prime := ⟨pp⟩
  let : CharP (MonoidAlgebra (ZMod p) H) p := ⟨fun m => by
    rw [MonoidAlgebra.natCast_def, single_eq_zero, ZMod.natCast_eq_zero_iff]⟩
  let X : MonoidAlgebra (ZMod p) H := ∑ x, single x (f x)
  have val (x : H) : X.coeff x = f x := by
    simp [X, coeff_sum, Finsupp.single_apply]
  have zero : X ^ 2 = 0 := by
    rw [sq]
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro y
    rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]
    simp only [val, sq0, coeff_zero, zero_apply]
  have high := pow_eq_zero_of_le pp.two_le zero
  have read := congrArg (fun V : MonoidAlgebra (ZMod p) H => V.coeff (t ^ p)) high
  have inj := (Nat.Coprime.pow_left_bijective (G := H)
    (by simpa only [Nat.card_eq_fintype_card] using cop.symm : (Nat.card H).Coprime p)).1
  have eq (x : H) : t ^ p = x ^ p ↔ t = x := inj.eq_iff
  simpa only [X, sum_pow_char, single_pow, ZMod.pow_card, coeff_sum,
    sum_apply, coeff_single, Finsupp.single_apply, eq, sum_ite_eq_of_mem _ _ _
      (mem_univ t), coeff_zero, zero_apply] using read

/-- Reflection converts the overlap into a square in the group algebra. -/
theorem reflected_profile (pp : p.Prime) (cop : p.Coprime (Fintype.card H))
    (f : H → ℕ) (ann : ∀ t, p ∣ ∑ x, f x * f (x * t))
    (c : H) (symm : ∀ x, f x = f (c / x)) (t : H) : p ∣ f t := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  refine square_zero pp cop (fun x => ↑(f x)) ?_ t
  intro y
  have eq (x : H) : f (x⁻¹ * y) = f (x * (c / y)) := by
    rw [symm (x⁻¹ * y)]
    congr 1
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ac_rfl
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr (ann (c / y))
  simpa only [eq, Nat.cast_sum, Nat.cast_mul] using h

end ConductorDescent.Interval
