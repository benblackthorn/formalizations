module

public import Cyc22BandEight64NoHoleRowMount
public import Cyc22RestLabels
public import Cyc22SquareKeys

/-!
# One-overlap parameters in the original parity and residue coordinates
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

/-- The minority column triple before scaling. -/
@[expose] def tri : Finset F := {1,4,-5}

/-- The six-site column layer before scaling. -/
@[expose] def wide : Finset F := tri ∪ {-2,3,-1}

/-- Both row layers include the point indexed by zero. -/
@[expose] def base : Finset F := insert 0 tri

/-- Pack two *ordered* layers into the original Fin 22 shore. -/
@[expose] noncomputable def join (E O : Finset F) : Shore :=
  Finset.univ.filter (fun i =>
    c22ActualSiteResidue i ∈ (if c22ActualSiteParity i = 0 then E else O))

/-- The even row layer fixes the convention for k. -/
@[expose] noncomputable def rows (y k : F) : Shore :=
  join (band y k base) (band y (-k) base)

/-- The six-column layer has parity ε. -/
@[expose] noncomputable def cols (z l : F) (ε : Fin 2) : Shore :=
  if ε = 0 then join (band z l wide) (band z l tri)
  else join (band z l tri) (band z l wide)

theorem join_even (E O : Finset F) : keys (join E O) 0 = E := by
  ext x
  rw [mem_keys, join, Finset.mem_filter, c22ActualSiteAtCRT_parity,
    c22ActualSiteAtCRT_residue, ite_eq_left rfl]
  exact and_iff_right (Finset.mem_univ _)

theorem join_odd (E O : Finset F) : keys (join E O) 1 = O := by
  ext x
  rw [mem_keys, join, Finset.mem_filter, c22ActualSiteAtCRT_parity,
    c22ActualSiteAtCRT_residue, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
  exact and_iff_right (Finset.mem_univ _)

theorem band_mem {x y k : F} {T : Finset F} :
    x ∈ band y k T ↔ ∃ r ∈ T, y+k*r = x :=
  Finset.mem_image

export Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed
  (affine_inj)

theorem tri_subset (z l : F) : band z l tri ⊆ band z l wide := by
  intro x hx
  obtain ⟨r, hr, hx⟩ := band_mem.mp hx
  exact band_mem.mpr ⟨r, Finset.mem_union_left _ hr, hx⟩

theorem base_mem (y k : F) : y ∈ band y k base :=
  band_mem.mpr ⟨0, Finset.mem_insert_self _ _, by rw [mul_zero, add_zero]⟩

/-- Both parities occur over y, not a single row with a merged coefficient. -/
theorem shared (y : F) {k : F} (hk : k ≠ 0) :
    band y k base ∩ band y (-k) base = {y} := by
  ext x
  rw [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨h₀,h₁⟩
    obtain ⟨r,hr,he⟩ := band_mem.mp h₀
    obtain ⟨s,hs,hf⟩ := band_mem.mp h₁
    have ht : k*r = k*(-s) := by
      rw [mul_neg, ← neg_mul]
      exact add_left_cancel (he.trans hf.symm)
    have eq := mul_left_cancel₀ hk ht
    have hz : r = 0 := by
      have hn : ∀ r ∈ base, -r ∈ base → r = 0 := by
        intro u hu
        simp only [base,tri,Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> decide
      apply hn r hr
      rwa [eq, neg_neg]
    rw [hz, mul_zero, add_zero] at he
    exact he.symm
  rintro rfl
  exact ⟨base_mem _ _, base_mem _ _⟩

theorem row_sizes (y : F) {k : F} (hk : k ≠ 0) :
    (rows y k).card = 8 ∧ majority (rows y k) = 4 ∧ doubles (rows y k) = 1 := by
  rw [← key_total, ← key_majority, ← key_inter, rows, join_even, join_odd,
    shared y hk, Finset.card_singleton, band_size y _ hk, band_size y _ (neg_ne_zero.mpr hk)]
  decide

theorem col_sizes (z : F) {l : F} (hl : l ≠ 0) (ε : Fin 2) :
    (cols z l ε).card = 9 ∧ majority (cols z l ε) = 6 ∧ doubles (cols z l ε) = 3 := by
  rw [← key_total, ← key_majority, ← key_inter, cols]
  split
  · rw [join_even, join_odd, Finset.inter_eq_right.mpr (tri_subset z l),
      band_size z _ hl, band_size z _ hl]
    decide
  · rw [join_even, join_odd, Finset.inter_eq_left.mpr (tri_subset z l),
      band_size z _ hl, band_size z _ hl]
    decide

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Balanced
end
