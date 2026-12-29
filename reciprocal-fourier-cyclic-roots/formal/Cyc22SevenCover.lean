module

public import Cyc22SevenTenth

/-!
# Recover all nine labelled columns from one inclusion
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem outside (r : F) :
    r ∈ (Finset.univ \ ({1, -1} : Finset F)) ↔ r ≠ 1 ∧ r ≠ -1 := by
  simp

/-- The actual nine physical columns exhaust V if they are in V. The values of
col at ±1 are not used and can be arbitrary. -/
theorem nine_cover (V : Shore) (hv : V.card = 9) (col : F → Fin 22)
    (z d : F) (hd : d ≠ 0)
    (hcol : ∀ r : F, r ≠ 1 → r ≠ -1 → c22ActualSiteResidue (col r) = z+d*r)
    (hin : ∀ r : F, r ≠ 1 → r ≠ -1 → col r ∈ V) :
    ∀ c ∈ V, ∃ r : F, r ≠ 1 ∧ r ≠ -1 ∧ col r = c := by
  let S := Finset.univ \ ({1,-1} : Finset F)
  have hs : S.card = 9 := by
    unfold S
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
      show ({1, -1} : Finset F).card = 2 by decide]
  have hi : Set.InjOn col (↑S : Set F) := by
    intro r hr s ht he
    obtain ⟨hr₁, hr₂⟩ := (outside r).mp hr
    obtain ⟨hs₁, hs₂⟩ := (outside s).mp ht
    have h := congrArg c22ActualSiteResidue he
    rw [hcol r hr₁ hr₂, hcol s hs₁ hs₂] at h
    exact mul_left_cancel₀ hd (add_left_cancel h)
  have he : S.image col = V := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hp, hm⟩ := (outside r).mp hr
      exact hin r hp hm
    · exact le_of_eq (hv.trans (hs.symm.trans (Finset.card_image_iff.mpr hi).symm))
  intro c hc
  rw [← he] at hc
  obtain ⟨r, hr, he'⟩ := Finset.mem_image.mp hc
  exact ⟨r, ((outside r).mp hr).1, ((outside r).mp hr).2, he'⟩

/-- The exact restored column is fresh in V, and the same physical row relation
holds on every column after inserting it. -/
theorem restored_mask (q : C22ProjectiveRoot) (V : Shore) (M : Finset F)
    (row : F → Fin 22) (j : Fin 22) (A : F → ℂ) (B η : ℂ) (col : F → Fin 22)
    (k : F) (hres : Restores q M row j A B η col k)
    (hcover : ∀ c ∈ V, ∃ r : F, r ≠ 1 ∧ r ≠ -1 ∧ col r = c)
    (hdep : ∀ r : F, r ≠ 1 → r ≠ -1 → entrySum q M row j A B (col r) = 0) :
    ∃ c : Fin 22, c ∉ V ∧ c22ActualSiteResidue c = k ∧
      η * (-1 : ℂ) ^ (c22ActualSiteParity c).val = -1 ∧
      ∀ w ∈ insert c V, entrySum q M row j A B w = 0 := by
  obtain ⟨c, hk, hs, hf, hz⟩ := hres
  refine ⟨c, ?_, hk, hs, ?_⟩
  · intro hc
    obtain ⟨r, hp, hm, he⟩ := hcover c hc
    exact hf r hp hm he.symm
  · intro w hw
    rcases Finset.mem_insert.mp hw with he | he
    · rw [he]
      exact hz
    obtain ⟨r, hp, hm, he'⟩ := hcover w he
    rw [← he']
    exact hdep r hp hm

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
