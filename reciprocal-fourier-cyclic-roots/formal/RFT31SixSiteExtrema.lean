module

public import RFT31SixSiteRange

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Six

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation ℂ Γ} {I J K : Finset Site} {z : Site → ℂ} {u : ℂ}

variable (r : Range v I z)

theorem upperBound {p : Edge} (hp : p ∈ I ×ˢ I) :
    v (scaled z p) ≤ topSize r := by
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
  rw [valueForm]
  exact mul_le_mul_of_nonneg_left
    (div_le_div₀ zero_le (r.bounds _ ha).2 r.positive (r.bounds _ hb).1) zero_le

theorem atTop {p : Edge} (hp : p ∈ high r ×ˢ low r) :
    v (scaled z p) = topSize r := by
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
  rw [valueForm, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]

theorem belowTop {p : Edge} (hp : p ∈ I ×ˢ I) (hn : p ∉ high r ×ˢ low r) :
    v (scaled z p) < topSize r := by
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
  have hx := (r.bounds _ ha).2
  have hy := (r.bounds _ hb).1
  rw [valueForm]
  apply mul_lt_mul_of_pos_left _ (positiveFour v)
  rcases hx.lt_or_eq with h|h
  · exact div_lt_div₀ h hy zero_le r.positive
  rcases hy.lt_or_eq with he|he
  · exact div_lt_div₀' hx he (hiPos r) r.positive
  exact (hn (Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨ha,h⟩,Finset.mem_filter.mpr ⟨hb,he.symm⟩⟩)).elim

theorem sumBound (h : Site) : v (readGap I z h) ≤ topSize r := by
  apply v.map_sum_le
  intro p hp
  exact upperBound r (Finset.mem_filter.mp hp).1

theorem sizesDiffer (hv : v 2 < 1) (ht : 1 ≤ topSize r) : r.lo < r.hi := by
  apply (geLow r).lt_of_ne
  intro he
  have hs : topSize r = v 4 := by
    rw [topSize, ← he, div_self r.positive.ne', mul_one]
  exact (not_le.mpr ((smallFour hv).trans hv)) (ht.trans_eq hs)

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Six
