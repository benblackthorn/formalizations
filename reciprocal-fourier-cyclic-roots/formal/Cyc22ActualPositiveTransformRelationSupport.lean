module

public import Cyc22ActualPositiveTransformCore
public import Mathlib.Data.Fintype.BigOperators

public section

/-! The actual C22 coefficient relation as one same-q positive transform. Use the original
Fourier coefficients as the input word and keep each Fin 22 label. The original coordinate
coefficients are the negative of their positive transform; negation does not alter support. No
CRT reindex, reduction, rigidity alternative, or cap-ten conclusion. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Fourier coefficients extracted from a tagged linear relation. -/
@[expose] def c22ActualRelationFourierWord (d : FourierTag22 → ℂ) : Fin 22 → ℂ :=
  fun j => d (Sum.inr j)

open Classical in
/-- Sites supporting a complex word of length twenty-two. -/
@[expose] noncomputable def c22ActualWordSupport (w : Fin 22 → ℂ) : Finset (Fin 22) :=
  Finset.univ.filter fun a => w a ≠ 0

/-- Read the actual same-q relation at the original coordinate probe. -/
theorem c22Actual_coordinateCoeff_eq_neg_positiveTransform (q : C22ProjectiveRoot)
    (d : FourierTag22 → ℂ)
    (hRel : (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (a : Fin 22) :
    d (Sum.inl a) = -c22ActualPositiveTransform q (c22ActualRelationFourierWord d) a := by
  let D := c22PhysicalProjectiveDecone q
  have hAt : (∑ i : FourierTag22, d i * D.coefficient i a) = 0 := by
    simpa only [ProjectiveDeconeData.coefficient, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, LinearMap.zero_apply] using
      congrArg (fun f : C22ProjectiveForm => f (coordinateVector a)) hRel
  have hCoordinate :
      (∑ i : Fin 22, d (Sum.inl i) * D.coefficient (Sum.inl i) a) = d (Sum.inl a) := by
    calc
      _ = d (Sum.inl a) * D.coefficient (Sum.inl a) a := by
        refine Finset.sum_eq_single a ?_ ?_
        · intro i _ hi
          rw [c22PhysicalProjective_coordinateCoefficient q i a, ite_eq_right hi.symm, mul_zero]
        · intro h
          exact (h (Finset.mem_univ a)).elim
      _ = _ := by rw [c22PhysicalProjective_coordinateCoefficient q a a, ite_eq_left rfl, mul_one]
  rw [Fintype.sum_sum_type, hCoordinate] at hAt
  simpa only [D, c22ActualPositiveTransform, c22ActualRelationFourierWord,
    c22PhysicalProjective_fourierCoefficient] using (eq_neg_of_add_eq_zero_left hAt)

theorem c22Actual_relationFourierWord_ne_zero (q : C22ProjectiveRoot)
    (d : FourierTag22 → ℂ) (hd : d ≠ 0)
    (hRel : (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0) :
    c22ActualRelationFourierWord d ≠ 0 := by
  intro h
  apply hd
  funext i
  change d i = 0
  cases i with
  | inl a =>
    rw [c22Actual_coordinateCoeff_eq_neg_positiveTransform q d hRel a, h]
    simp [c22ActualPositiveTransform]
  | inr j => exact congrFun h j

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
