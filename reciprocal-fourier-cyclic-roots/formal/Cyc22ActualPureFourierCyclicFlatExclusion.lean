module

public import Cyc22ActualPureFourierOddCoordinateColoop
public import Cyc22ActualPureFourierFlatParityClosure
public import Cyc22ActualPureFourierPrimeSupportBound
public import Cyc22ActualBalancedProperCyclicFlatComplement
public import Cyc22ActualBalancedProperShoreBounds

public section

/-! Exclude a nonzero relation with only one Fourier parity on a literal proper balanced C22
cyclic flat of Fourier width at most eleven. Below eleven the full parity forced by flatness
already exceeds the width. At eleven, balance makes the coordinate shore odd and the original
erasure rank strictly drops, contradicting no coloop. This does not exclude a mixed relation,
handle a pure coordinate shore, or prove a rank floor. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- At actual width at most eleven (including the balanced 11+11
midpoint), the only supported relation confined to one Fourier
parity is the zero relation. -/
theorem c22Actual_pureFourierRelation_eq_zero_of_properBalancedCyclicFlat_of_fourierWidth_le_eleven
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E) (hWidth : E.toRight.card ≤ 11)
    (c : FourierTag22 → ℂ) (s : Fin 2)
    (hRel : (∑ i : FourierTag22, c i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hSelected : ∀ i : FourierTag22, c i ≠ 0 → i ∈ E)
    (hParity : ∀ j : Fin 22, c (Sum.inr j) ≠ 0 → j.val % 2 = s.val) : c = 0 := by
  classical
  by_contra hc
  let A := (Finset.univ : Finset (ZMod 11)).map (c22FourierParityEmbedding s)
  have hCard : A.card = 11 := by simp only [A, Finset.card_map, Finset.card_univ, ZMod.card]
  have hSub : A ⊆ E.toRight := by
    intro j hj
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hj
    have hPar : (c22FourierParityEmbedding s r).val % 2 = s.val := by
      change (2 * r.val + s.val) % 2 = s.val
      have hs := s.isLt
      omega
    exact Finset.mem_toRight.mpr (c22Actual_sameParity_fourierTag_mem_of_pureRelation_of_flat
      q E c s hc hRel hParity hSelected hCyc.flat _ hPar)
  have hLower : 11 ≤ E.toRight.card := by
    simpa only [hCard] using Finset.card_le_card hSub
  have hRight : E.toRight.card = 11 := le_antisymm hWidth hLower
  have hLeft : E.toLeft.card = 11 :=
    ((c22Actual_balance_iff_equal_shore_cards q E).mp hCyc.balanced).trans hRight
  have hOdd : E.toLeft.card % 2 = 1 := by
    simp only [hLeft]
  obtain ⟨b, hb, hDrop⟩ := c22Actual_coordinate_coloop_of_pureFourierRelation_of_odd_left_width
    q E c s hc hRel hParity hSelected hCyc.flat hWidth hOdd
  rw [hCyc.noColoop (Sum.inl b) hb] at hDrop
  exact (lt_irrefl _) hDrop

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
