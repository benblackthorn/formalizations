module

public import Cyclic22ShoreRelationTransport
public import Cyclic22ThetaSemilinearEquiv
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Sum

/-! Literal tagged C22 relation and support exchange. Full tagged coefficients may be
zero-extended from selected labels. No claim about rank or cyclic flats. -/

public section

open scoped BigOperators ComplexConjugate

namespace Legendre.Kary.Signed.Cyclic22Shore

/-- Disjoint time and frequency labels for order 22. -/
abbrev FourierTag22 := Sum (Fin 22) (Fin 22)

/-- Preserve the physical label and exchange only its shore tag. -/
@[expose] def tagSwap22 : FourierTag22 ≃ FourierTag22 :=
  Equiv.sumComm (Fin 22) (Fin 22)

/-- Coordinate column or positive Fourier column according to the tag. -/
@[expose] noncomputable def taggedColumn22 (q : ℂ) : FourierTag22 → Fin 22 → ℂ
  | .inl a => coordinateColumn (K := ℂ) a
  | .inr j => fun x => positiveFourier22 q x j

/-- Scale one over 22 on coordinate labels and one on frequency labels. -/
noncomputable def tagScale22 : FourierTag22 → ℂ
  | .inl _ => 1 / 22
  | .inr _ => 1

/-- Target coordinate coefficients are the old Fourier coefficients
conjugated; target Fourier coefficients are the old coordinate
coefficients conjugated and divided by 22. -/
noncomputable def swappedCoefficient22 (c : FourierTag22 → ℂ) : FourierTag22 → ℂ
  | .inl j => conj (c (.inr j))
  | .inr a => conj (c (.inl a)) / 22

private theorem taggedProduct22 {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    conjugateProduct22 (starRingEnd ℂ) (positiveFourier22 q) :=
  fun x j => positive_fourier22_mul_conj hq x j

private theorem taggedImage22 {q : ℂ} (hq : IsPrimitiveRoot q 22) (i : FourierTag22) :
    fourierTheta22Equiv hq (taggedColumn22 q i) =
      tagScale22 i • taggedColumn22 q (tagSwap22 i) := by
  rw [fourierTheta22Equiv_apply]
  cases i with
  | inl a =>
      funext x
      change theta22 (starRingEnd ℂ) (positiveFourier22 q)
          (coordinateColumn (K := ℂ) a) x =
        (1 / (22 : ℂ)) * positiveFourier22 q x a
      rw [theta22_coordinate]
      simpa only [div_eq_mul_inv, one_mul] using
        mul_comm (positiveFourier22 q x a) ((22 : ℂ)⁻¹)
  | inr j =>
      funext x
      change theta22 (starRingEnd ℂ) (positiveFourier22 q)
          (fun y => positiveFourier22 q y j) x =
        (1 : ℂ) * coordinateColumn (K := ℂ) j x
      rw [theta22_fourier (starRingEnd ℂ) (positiveFourier22 q)
        (taggedProduct22 hq) complex22_ne_zero j x, one_mul]

private theorem tagScale22_ne_zero (i : FourierTag22) : tagScale22 i ≠ 0 := by
  cases i with
  | inl _ => exact div_ne_zero one_ne_zero complex22_ne_zero
  | inr _ => exact one_ne_zero

private theorem transportedCoeff_tag22 (c : FourierTag22 → ℂ) (j : FourierTag22) :
    transportedCoeff (starRingEnd ℂ) tagSwap22 tagScale22 c j = swappedCoefficient22 c j := by
  cases j with
  | inl x =>
      change conj (c (.inr x)) * (1 : ℂ) = conj (c (.inr x))
      rw [mul_one]
  | inr a =>
      change conj (c (.inl a)) * (1 / (22 : ℂ)) = conj (c (.inl a)) / 22
      simp only [div_eq_mul_inv, one_mul]

/-- Relation equality and pointwise support are preserved on the literal
exchanged shore labels, including zero coefficients at unselected labels. -/
theorem tagged_shore_exchange22 {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (c : FourierTag22 → ℂ) :
    (((∑ i : FourierTag22, c i • taggedColumn22 q i) = 0) ↔
      ((∑ j : FourierTag22, swappedCoefficient22 c j • taggedColumn22 q j) = 0)) ∧
      (∀ i, swappedCoefficient22 c (tagSwap22 i) ≠ 0 ↔ c i ≠ 0) := by
  simpa only [transportedCoeff_tag22] using
    relation_iff_and_support (σ := starRingEnd ℂ) (τ := starRingEnd ℂ)
      (fourierTheta22Equiv hq) tagSwap22 (taggedColumn22 q) (taggedColumn22 q)
      tagScale22 c (taggedImage22 hq) tagScale22_ne_zero

end Legendre.Kary.Signed.Cyclic22Shore
