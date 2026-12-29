module

public import Cyc22SixSingleData

/-! Exactly the four missing directions on the original residue layers. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Both the six majority sites and the other minority residue are removed. -/
@[expose] noncomputable def gaps (M : Finset F) (y k : F) : Finset F :=
  ((insert (y+k) M)ᶜ).image (fun r => y-r)

variable {M : Finset F} {y k t : F}

theorem gaps_card (hm : M.card = 6) (hn : y+k ∉ M) :
    (gaps M y k).card = 4 := by
  have hi : Function.Injective (fun r : F => y-r) := by
    intro a b h
    calc
      a = y-(y-a) := by ring
      _ = y-(y-b) := congrArg (fun z : F => y-z) h
      _ = b := by ring
  have hc : Fintype.card F = 11 := ZMod.card 11
  rw [gaps, Finset.card_image_of_injective _ hi, Finset.card_compl,
    hc, Finset.card_insert_of_notMem hn, hm]

theorem gaps_missing (ht : t ∈ gaps M y k) : Missing M y k t := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
  rw [Finset.mem_compl, Finset.mem_insert, not_or] at hr
  constructor
  · have he : k + (y - r) = y+k-r := by ring
    rw [he]
    exact sub_ne_zero.mpr (Ne.symm hr.1)
  intro u hu
  rw [show u-y+(y-r) = u-r by ring]
  exact sub_ne_zero.mpr (fun h => hr.2 (h ▸ hu))

theorem gaps_ne (hy : y ∈ M) (ht : t ∈ gaps M y k) : t ≠ 0 := by
  simpa only [sub_self, zero_add] using (gaps_missing ht).2 y hy

theorem gaps_off (ht : t ∈ gaps M y k) : t ≠ -k := by
  intro h
  exact (gaps_missing ht).1 (by rw [h, add_neg_cancel])

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
