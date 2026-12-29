module

public import Cyc22BalancedSites

/-!
# Recover the common site, two independent scales, column center and parity
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount_card → band_size

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount → band

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Balanced

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The first nonzero offset is the only normalized one whose fourfold
multiple is still a point of the same short layer. -/
private theorem unit_marker {r : F} (hr : r ∈ base) (hn : r ≠ 0)
    (h4 : 4*r ∈ base) : r = 1 := by
  simp only [base, tri, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact (hn rfl).elim
  · rfl
  · exact ((show (4: F)*4 ∉ base by decide) h4).elim
  · exact ((show (4: F)*(-5) ∉ base by decide) h4).elim

/-- Works for the even row layer and for the minority column triple. -/
theorem recover_scale {T : Finset F} (hT : T = base ∨ T = tri)
    {y k l : F} (hk : k ≠ 0) (hl : l ≠ 0) (hb : band y k T = band y l T) :
    k = l := by
  have hs : T ⊆ base := by
    rcases hT with rfl | rfl
    · exact fun _ h => h
    · exact Finset.subset_insert _ _
  have h₁ : (1 : F) ∈ T := by rcases hT with rfl | rfl <;> decide
  have h₄ : (4 : F) ∈ T := by rcases hT with rfl | rfl <;> decide
  have get (t : F) (ht : t ∈ T) : ∃ u ∈ T, l*u = k*t := by
    have e : y+k*t ∈ band y l T := by
      rw [← hb]
      exact band_mem.mpr ⟨t, ht, rfl⟩
    obtain ⟨u, hu, he⟩ := band_mem.mp e
    exact ⟨u, hu, add_left_cancel he⟩
  obtain ⟨r,hr,he⟩ := get 1 h₁
  obtain ⟨s,hs',hf⟩ := get 4 h₄
  rw [mul_one] at he
  have hn : r ≠ 0 := by
    intro hz
    exact hk (by rw [← he, hz, mul_zero])
  have ht : 4*r = s := by
    apply mul_left_cancel₀ hl
    rw [hf, ← he]
    ring
  have hu : 4*r ∈ base := by rw [ht]; exact hs hs'
  rw [unit_marker (hs hr) hn hu, mul_one] at he
  exact he.symm

theorem recover_rows {y y' k k' : F} (hk : k ≠ 0) (hk' : k' ≠ 0)
    (he : rows y k = rows y' k') : y = y' ∧ k = k' := by
  have h₀ := congrArg (fun U => keys U 0) he
  have h₁ := congrArg (fun U => keys U 1) he
  simp only [rows, join_even, join_odd] at h₀ h₁
  have hy : y = y' := by
    have h : y ∈ band y' k' base ∩ band y' (-k') base := by
      rw [← h₀, ← h₁]
      exact Finset.mem_inter.mpr ⟨base_mem _ _, base_mem _ _⟩
    rwa [shared y' hk', Finset.mem_singleton] at h
  subst y'
  exact ⟨rfl, recover_scale (.inl rfl) hk hk' h₀⟩

private theorem triple_sum (z : F) {l : F} (hl : l ≠ 0) :
    (∑ t ∈ band z l tri, t) = 3*z := by
  rw [band, Finset.sum_image (affine_inj z hl).injOn, tri,
    Finset.sum_insert (show (1 : F) ∉ ({4,-5} : Finset F) by decide),
    Finset.sum_insert (show (4 : F) ∉ ({-5} : Finset F) by decide),
    Finset.sum_singleton]
  ring

private theorem six_not_three {z z' l l' : F} (hl : l ≠ 0) (hl' : l' ≠ 0)
    (he : band z l wide = band z' l' tri) : False := by
  have h := congrArg Finset.card he
  rw [band_size z _ hl, band_size z' _ hl'] at h
  exact (show wide.card ≠ tri.card by decide) h

theorem recover_cols {z z' l l' : F} {ε ε' : Fin 2} (hl : l ≠ 0) (hl' : l' ≠ 0)
    (he : cols z l ε = cols z' l' ε') : z = z' ∧ l = l' ∧ ε = ε' := by
  have h₀ := congrArg (fun V => keys V 0) he
  have h₁ := congrArg (fun V => keys V 1) he
  have hb : ε = ε' ∧ band z l tri = band z' l' tri := by
    by_cases h : ε = 0 <;> by_cases h' : ε' = 0 <;>
      simp only [cols,h,h',ite_true,ite_false,join_even,join_odd] at h₀ h₁
    · exact ⟨h.trans h'.symm, h₁⟩
    · exact (six_not_three hl hl' h₀).elim
    · exact (six_not_three hl' hl h₀.symm).elim
    · exact ⟨by omega, h₀⟩
  have hz : z = z' := by
    apply mul_left_cancel₀ (show (3 : F) ≠ 0 by decide)
    rw [← triple_sum z hl, hb.2, triple_sum z' hl']
  subst z'
  exact ⟨rfl, recover_scale (.inr rfl) hl hl' hb.2, hb.1⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Balanced
end
