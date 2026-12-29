module

public import RFT31SixSiteProduct
public import RFT31SixSiteBands

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Six

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation ℂ Γ} {I J K : Finset Site} {z : Site → ℂ} {u : ℂ}

variable (r : Range v I z)

theorem crossCount (T : Finset Site) {b : Γ} (hb : 0 < b)
    (hs : ∀ h ∈ T, b ≤ v (readGap I z h))
    (hc : ∀ p ∈ I ×ˢ I, p ∉ high r ×ˢ low r → v (scaled z p) < b) :
    T.card ≤ (high r).card * (low r).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_surjOn gap
  intro h hh
  by_contra hn
  have ht : v (readGap I z h) < b := by
    apply v.map_sum_lt' hb
    intro p hp
    obtain ⟨hI,he⟩ := Finset.mem_filter.mp hp
    exact hc p hI (fun hq => hn ⟨p,hq,he⟩)
  exact (not_lt.mpr (hs h hh)) ht

theorem sixUsed (hc : I.card = 6) (hd : r.lo < r.hi)
    (h8 : 8 ≤ (high r).card * (low r).card) :
    high r ∪ low r = I ∧ (high r).card * (low r).card ≤ 9 := by
  have ha := Finset.card_le_card (included r)
  rw [joined r hd,hc] at ha
  have hm := products (Finset.card_pos.mpr (highExists r))
    (Finset.card_pos.mpr (lowExists r)) ha
  refine ⟨Finset.eq_of_subset_of_card_le (included r) ?_,hm.2.1⟩
  rw [joined r hd, hc]
  exact (hm.2.2 h8).ge

theorem elsewhere (hv : v 2 < 1) (hf : high r ∪ low r = I)
    (p : Edge) (hp : p ∈ I ×ˢ I) (hn : p ∉ high r ×ˢ low r) :
    v (scaled z p) < v 2 := by
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  have hu : v (z p.1) ≤ v (z p.2) := by
    rcases Finset.mem_union.mp (show p.1 ∈ high r ∪ low r by rw [hf]; exact hx) with h|h
    · rcases Finset.mem_union.mp (show p.2 ∈ high r ∪ low r by rw [hf]; exact hy) with k|k
      · exact (r.bounds _ hx).2.trans_eq (Finset.mem_filter.mp k).2.symm
      · exact (hn (Finset.mem_product.mpr ⟨h,k⟩)).elim
    · exact (Finset.mem_filter.mp h).2.trans_le (r.bounds _ hy).1
  rw [valueForm]
  have hd := (div_le_one₀ (r.positive.trans_le (r.bounds _ hy).1)).mpr hu
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hd) (smallFour hv)

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Six
