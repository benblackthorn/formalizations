module

public import RFT31SixSiteSizes
public import Mathlib.Data.Finset.Max

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Six

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation ℂ Γ} {I J K : Finset Site} {z : Site → ℂ} {u : ℂ}

/-- Attained positive lower and upper valuation bounds on the selected sites. -/
structure Range (v : Valuation ℂ Γ) (I : Finset Site) (z : Site → ℂ) where
  /-- Least attained valuation on the site set. -/
  lo : Γ
  /-- Greatest attained valuation on the site set. -/
  hi : Γ
  positive : 0 < lo
  bounds : ∀ i ∈ I, lo ≤ v (z i) ∧ v (z i) ≤ hi
  upper : ∃ i ∈ I, v (z i) = hi
  lower : ∃ i ∈ I, v (z i) = lo

theorem rangeExists (v : Valuation ℂ Γ) (hi : I.Nonempty)
    (hz : ∀ i ∈ I, z i ≠ 0) : Nonempty (Range v I z) := by
  obtain ⟨a,ha,hm⟩ := Finset.exists_min_image I (fun i => v (z i)) hi
  obtain ⟨b,hb,hn⟩ := Finset.exists_max_image I (fun i => v (z i)) hi
  exact ⟨⟨_,_,v.pos_iff.mpr (hz a ha),fun i h => ⟨hm i h,hn i h⟩,
    ⟨b,hb,rfl⟩,⟨a,ha,rfl⟩⟩⟩

variable (r : Range v I z)

open scoped Classical

/-- Sites attaining the upper valuation bound. -/
noncomputable abbrev high := I.filter (fun i => v (z i) = r.hi)
/-- Sites attaining the lower valuation bound. -/
noncomputable abbrev low := I.filter (fun i => v (z i) = r.lo)
/-- The value of four multiplied by the ratio of the upper and lower valuations. -/
noncomputable abbrev topSize := v 4 * (r.hi / r.lo)

theorem highExists : (high r).Nonempty := by
  obtain ⟨i,hi,h⟩ := r.upper
  exact ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩⟩

theorem lowExists : (low r).Nonempty := by
  obtain ⟨i,hi,h⟩ := r.lower
  exact ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩⟩

theorem geLow : r.lo ≤ r.hi := by
  obtain ⟨i,hi,_⟩ := r.lower
  exact (r.bounds i hi).1.trans (r.bounds i hi).2

theorem hiPos : 0 < r.hi := r.positive.trans_le (geLow r)

theorem valueForm (p : Edge) :
    v (scaled z p) = v 4 * (v (z p.1) / v (z p.2)) := by
  rw [scaled, map_mul, v.map_div]

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Six
