module

public import RFT31SixSiteExtrema
public import RFT31SixSiteUnique

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Six

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation ℂ Γ} {I J K : Finset Site} {z : Site → ℂ} {u : ℂ}

variable (r : Range v I z)

theorem included : high r ∪ low r ⊆ I := by
  intro p hp
  rcases Finset.mem_union.mp hp with h|h <;> exact (Finset.mem_filter.mp h).1

theorem productIn {p : Edge} (hp : p ∈ high r ×ˢ low r) : p ∈ I ×ˢ I := by
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
  exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hv).1⟩

theorem joined (hd : r.lo < r.hi) :
    (high r ∪ low r).card = (high r).card + (low r).card := by
  apply Finset.card_union_of_disjoint
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  exact hd.ne ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hi).2)

theorem topObserved (hc : I.card = 6) (hd : r.lo < r.hi) :
    ∃ h, v (readGap I z h) = topSize r := by
  have he := Finset.card_le_card (included r)
  rw [joined r hd,hc] at he
  obtain ⟨p,hp,hu⟩ := uniqueGap (highExists r) (lowExists r) he
  refine ⟨gap p,?_⟩
  have hm : p ∈ atGap I I (gap p) := Finset.mem_filter.mpr ⟨productIn r hp,rfl⟩
  rw [readGap, ← atTop r hp]
  apply v.map_sum_eq_of_lt hm
  intro q hq
  obtain ⟨hq',hn⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hI,hs⟩ := Finset.mem_filter.mp hq'
  rw [atTop r hp]
  exact belowTop r hI (fun h => hn (Finset.mem_singleton.mpr (hu q h hs)))

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Six
