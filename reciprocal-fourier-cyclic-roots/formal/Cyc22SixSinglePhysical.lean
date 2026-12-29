module

public import Cyc22SixSingleData
public import Cyc22SixSingleShore
public import Cyc22SevenChannelLoss
public import Cyc22SevenParent

/-! Restore exactly the original eight-row dependence, with zero at the unshared minority row. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem vanish (q : C22ProjectiveRoot) (M : Finset F) (α β : Fin 2) (y z : F)
    (C : F → ℂ) (hy : y ∈ M) (j : Fin 22)
    (hj : signal q M y C (c22ActualSiteResidue j - z) =
      colourBit β (c22ActualSiteParity j)) :
    entrySum q M (c22ActualSiteAtCRT α) (c22ActualSiteAtCRT (opposite α) y)
      (back q y z C) ((-1 : ℂ) ^ β.val) j = 0 := by
  have hs : (∑ r ∈ M, back q y z C r * q.val ^ ((c22ActualSiteAtCRT α r).val * j.val)) =
      common q α y j * (2 * signal q M y C (c22ActualSiteResidue j - z) - 1) := by
    simp only [majority_entry, ← Finset.mul_sum, Finset.sum_sub_distrib, signal]
    simp [hy]
  rw [entrySum, hs, minority_entry, hj]
  ring

/-- The original U and the same q are retained. No positivity or rank
claim on any larger column set is an input. -/
theorem physical_loss (q : C22ProjectiveRoot) (U W : Shore) (M : Finset F)
    (α β : Fin 2) (y z : F) (C : F → ℂ) (hy : y ∈ M)
    (hr : ∀ r ∈ M, c22ActualSiteAtCRT α r ∈ U)
    (hj : c22ActualSiteAtCRT (opposite α) y ∈ U)
    (hs : ∀ j ∈ W, signal q M y C (c22ActualSiteResidue j - z) =
      colourBit β (c22ActualSiteParity j)) :
    0 < loss q (sites (U,W)) := by
  refine positive_on q U W M (c22ActualSiteAtCRT α)
    (c22ActualSiteAtCRT (opposite α) y) α ?_ ?_ hr hj
    (back q y z C) ((-1 : ℂ) ^ β.val) ?_ ?_
  · rw [c22ActualSiteAtCRT_parity]
    exact opposite_sum α
  · exact fun r _ => ⟨c22ActualSiteAtCRT_parity α r, c22ActualSiteAtCRT_residue α r⟩
  · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  · exact fun j hm => vanish q M α β y z C hy j (hs j hm)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
