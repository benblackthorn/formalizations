module

public import Cyc22ActualPureFourierCyclicFlatExclusion
public import Cyc22ActualPureCoordinateCyclicFlatExclusion

public section

/-! The actual balanced midpoint (and the literal at-most-eleven width guard): every nonzero
supported relation has a live coefficient in each parity on each original shore. A missing
parity places all nonzero coefficients on its opposite parity; the corresponding pure exclusion
then makes the full relation zero. This is not a support size estimate, independence statement,
rank floor, or M10 proof. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- For each literal parity there is a selected coordinate tag and a
selected Fourier tag with a nonzero coefficient in this same relation. -/
theorem c22Actual_nonzeroRelation_live_each_shore_parity_of_width_le_eleven
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card ≤ 11) (hRight : E.toRight.card ≤ 11)
    (c : FourierTag22 → ℂ) (hc : c ≠ 0)
    (hRel : (∑ i : FourierTag22, c i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hSelected : ∀ i : FourierTag22, c i ≠ 0 → i ∈ E) :
    ∀ t : Fin 2,
      (∃ a : Fin 22, Sum.inl a ∈ E ∧ a.val % 2 = t.val ∧ c (Sum.inl a) ≠ 0) ∧
      (∃ j : Fin 22, Sum.inr j ∈ E ∧ j.val % 2 = t.val ∧ c (Sum.inr j) ≠ 0) := by
  have hCoordOnly :=
   c22Actual_pureCoordinateRelation_eq_zero_of_properBalancedCyclicFlat_of_coordinateWidth_le_eleven
  have hFourierOnly :=
    c22Actual_pureFourierRelation_eq_zero_of_properBalancedCyclicFlat_of_fourierWidth_le_eleven
  intro t
  let t' : Fin 2 := ⟨1 - t.val, by have h := t.isLt; omega⟩
  have hOther (a : Fin 22) (h : a.val % 2 ≠ t.val) : a.val % 2 = t'.val := by
    have ht := t.isLt
    have ha := Nat.mod_lt a.val (by decide : (0 : ℕ) < 2)
    change a.val % 2 = 1 - t.val
    omega
  constructor
  · by_contra hMissing
    have hPure (a : Fin 22) (ha : c (Sum.inl a) ≠ 0) : a.val % 2 = t'.val :=
      hOther a (fun h => hMissing ⟨a, hSelected (Sum.inl a) ha, h, ha⟩)
    exact hc (hCoordOnly
      q E hCyc hLeft c t' hRel hSelected hPure)
  · by_contra hMissing
    have hPure (j : Fin 22) (hj : c (Sum.inr j) ≠ 0) : j.val % 2 = t'.val :=
      hOther j (fun h => hMissing ⟨j, hSelected (Sum.inr j) hj, h, hj⟩)
    exact hc (hFourierOnly
      q E hCyc hRight c t' hRel hSelected hPure)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
