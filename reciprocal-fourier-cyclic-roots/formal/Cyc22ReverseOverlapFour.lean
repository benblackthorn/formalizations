module

public import Cyc22ReverseOverlapLast
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The four actual equations annihilate a nonzero vector, so the complex determinant vanishes. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {R S C D : Keys} {P a : Signal} {b : ℂ}

theorem Border.four (z : Border q R S C D P a b) {t u : F} (ht : t ∈ D) (hu : u ∈ D)
    (h : Order (R ∪ S)ᶜ 3) (e : Order Cᶜ 4) :
    (block (phase q) (key h) (key e) (S.erase 0) t u).mulVec (fun j => a (key e j)) = 0 := by
  funext i
  change (∑ j, block (phase q) (key h) (key e) (S.erase 0) t u i j * a (key e j)) = 0
  by_cases hi : i.val < 3
  · simp only [block, Matrix.of_apply, dite_eq_left hi]
    let s : Fin 3 := ⟨i.val, hi⟩
    have zero := (z.ordered e (key h s)).trans (z.holes (key h s) (h s).property)
    refine Eq.trans ?_ zero
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  · simp only [block, Matrix.of_apply, dite_eq_right hi]
    exact (key_sum e (fun w => lastEntry (phase q) (S.erase 0) t u w * a w)).trans
      (z.last ht hu)

theorem Border.singular (z : Border q R S C D P a b) {t u : F} (ht : t ∈ D) (hu : u ∈ D)
    (h : Order (R ∪ S)ᶜ 3) (e : Order Cᶜ 4) :
    (block (phase q) (key h) (key e) (S.erase 0) t u).det = 0 := by
  let M := block (phase q) (key h) (key e) (S.erase 0) t u
  by_contra bad
  have inv : IsUnit M.det := isUnit_iff_ne_zero.mpr bad
  have eq := congrArg (fun v => (M⁻¹).mulVec v) (z.four ht hu h e)
  change (M⁻¹).mulVec (M.mulVec (fun j => a (key e j))) = (M⁻¹).mulVec 0 at eq
  rw [Matrix.mulVec_mulVec, M.nonsing_inv_mul inv, Matrix.one_mulVec,
    Matrix.mulVec_zero] at eq
  exact z.coefficients_ne e eq

theorem mass_zero (H : Fin 3 → F) (E : Fin 4 → F) (Y : Keys) (t u : F) :
    (block (fun _ => (1 : ℤ)) H E Y t u).det = 0 := by
  apply Matrix.det_zero_of_row_eq (M := block (fun _ => (1 : ℤ)) H E Y t u)
    (i := 0) (j := 1) (by decide)
  funext j
  rfl

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
