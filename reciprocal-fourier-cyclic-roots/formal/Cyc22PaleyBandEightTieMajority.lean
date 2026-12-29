module

import Cyc22PaleyBandEightSectorGeometry
public import Cyc22PaleyBandEightTieCount
import Mathlib.Data.Finset.Card
public import Cyc22PaleyBandEightHighCount

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

/-- Positive eight-by-eight masks of row majority seven and specified column majority. -/
@[expose] def batch (q : C22ProjectiveRoot) (j : ℕ) :=
  (positiveSites q 8 8).filter fun T => majority T.1 = 7 ∧ majority T.2 = j

theorem batch_separate (q : C22ProjectiveRoot) {i j : ℕ} (h : i ≠ j) :
    Disjoint (batch q i) (batch q j) := by
  refine Finset.disjoint_left.mpr fun T ha hb => ?_
  exact h ((Finset.mem_filter.mp ha).2.2.symm.trans (Finset.mem_filter.mp hb).2.2)

theorem seven_partition (q : C22ProjectiveRoot) :
    ((positiveSites q 8 8).filter fun T => majority T.1 = 7 ∧ majority T.2 < 7) =
      batch q 4 ∪ (batch q 5 ∪ batch q 6) := by
  ext T
  simp only [batch,Finset.mem_filter,Finset.mem_union]
  constructor
  · rintro ⟨hp,hu,hv⟩
    have hlo := (SectorJoin.bounds hp).2
    rcases (show majority T.2 = 4 ∨ majority T.2 = 5 ∨ majority T.2 = 6 by omega)
      with h|h|h
    · exact .inl ⟨hp,hu,h⟩
    · exact .inr (.inl ⟨hp,hu,h⟩)
    · exact .inr (.inr ⟨hp,hu,h⟩)
  · rintro (⟨hp,hu,hv⟩|⟨hp,hu,hv⟩|⟨hp,hu,hv⟩) <;> exact ⟨hp,hu,by omega⟩

/-- Exact first field of SectorJoin.Counts. The other three input
fields are neither supplied nor used by this declaration. -/
theorem majority_seven (q : C22ProjectiveRoot) :
    ((positiveSites q 8 8).filter fun T =>
      majority T.1 = 7 ∧ majority T.2 < 7).card = 459800 := by
  have hd : Disjoint (batch q 4) (batch q 5 ∪ batch q 6) := by
    refine Finset.disjoint_left.mpr fun T h₄ h => ?_
    rcases Finset.mem_union.mp h with h₅|h₆
    · exact Finset.disjoint_left.mp (batch_separate q (by decide : 4 ≠ 5)) h₄ h₅
    · exact Finset.disjoint_left.mp (batch_separate q (by decide : 4 ≠ 6)) h₄ h₆
  rw [seven_partition q,Finset.card_union_of_disjoint hd,
    Finset.card_union_of_disjoint (batch_separate q (by decide : 5 ≠ 6))]
  unfold batch
  rw [seven_four q,SevenFive.seven_five q,SevenSix.seven_six q]

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
