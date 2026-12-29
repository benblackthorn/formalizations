module

public import Cyc22SixSingleRow

/-! Recover the three required directions among the very same four gaps. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable (q : C22ProjectiveRoot) {M D : Finset F} {y k l : F}

private theorem two_neighbours (hd : PowerMask D l) (hl : l ≠ 0) (hk : k ≠ 0)
    (hc : D.card = 4) (hy : y ∈ M) (he : (gaps M y k).card = 4)
    (hr : ∀ t ∈ gaps M y k, price q D l t = price q D l (-k)) :
    ∃ u ∈ gaps M y k, ∃ v ∈ gaps M y k, price q D l (k+v) ≠ price q D l (k+u) := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (gaps M y k).card by omega)
  refine ⟨u, hu, ?_⟩
  by_contra hn
  apply no_fixed_shift hk he ((-k)^5) ((k+u)^5)
  · intro t ht
    exact (price_class q hd hl hc (gaps_ne hy ht) (neg_ne_zero.mpr hk)).mp (hr t ht)
  intro t ht
  apply (price_class q hd hl hc (gaps_missing ht).1 (gaps_missing hu).1).mp
  exact Classical.byContradiction (fun h => hn ⟨t, ht, h⟩)

theorem read_neighbours (hd : PowerMask D l) (hl : l ≠ 0) (hk : k ≠ 0)
    (hc : D.card = 4) (hy : y ∈ M) (he : (gaps M y k).card = 4)
    (hr : ∀ t ∈ gaps M y k, price q D l t = price q D l (-k)) :
    ∃ u ∈ gaps M y k, ∃ v ∈ gaps M y k, ∃ w ∈ gaps M y k, u ≠ v ∧
      price q D l (k+u) = price q D l (k+v) ∧
      price q D l (k+u) ≠ price q D l (k+w) := by
  obtain ⟨u,hu,v,hv,hvu⟩ := two_neighbours q hd hl hk hc hy he hr
  have hv' : v ∈ (gaps M y k).erase u :=
    Finset.mem_erase.mpr ⟨fun h => hvu (by rw [h]), hv⟩
  have he' := Finset.card_erase_of_mem hu
  have he'' := Finset.card_erase_of_mem hv'
  obtain ⟨w, hw⟩ := Finset.card_pos.mp
    (show 0 < (((gaps M y k).erase u).erase v).card by omega)
  simp only [Finset.mem_erase] at hw
  by_cases h : price q D l (k+w) = price q D l (k+u)
  · exact ⟨u, hu, w, hw.2.2, v, hv, hw.2.1.symm, h.symm, hvu.symm⟩
  have same {s : F} (hs : s ∈ gaps M y k)
      (hn : price q D l (k+s) ≠ price q D l (k+u)) :
      price q D l (k+s) = -1 - price q D l (k+u) :=
    price_other q hd hl (gaps_missing hs).1 (gaps_missing hu).1
      (fun hh => hn (price_held q hd (gaps_missing hs).1 (gaps_missing hu).1 hh))
  exact ⟨v, hv, w, hw.2.2, u, hu, hw.1.symm, (same hv hvu).trans (same hw.2.2 h).symm, hvu⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
