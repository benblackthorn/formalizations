module

public import Cyc22BandEight54Centered
public import Cyc22BandEight54ColumnChecks

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators
open NoHole64

noncomputable section

local notation "F₁₁" => ZMod 11

theorem rowScale_card : Fintype.card RowScale = 15 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]; decide

theorem colScale_card : Fintype.card ColScale = 870 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]; decide

theorem short_cover : Finset.univ.image shortScaled = centered 3 := by
  apply Finset.eq_of_subset_of_card_le
  · intro X hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    exact centered_image (mem_centered.mpr (row_data u.1)) _ (small_ne u)
  · rw [Finset.card_image_of_injective _ row_injective,
      Finset.card_univ,rowScale_card]
    have h := translated_bound 3 (by decide)
    rw [show Nat.choose 11 3 = 165 by decide] at h
    omega

private theorem image_in {A B : Type} [Fintype A] [DecidableEq B] (f : A → B) (s : Finset B)
    (h : ∀ x, f x ∈ s) : Finset.univ.image f ⊆ s := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
  exact h x

theorem image_iff {A B : Type} [Fintype A] [DecidableEq B] (f : A → B) (y : B) :
    y ∈ Finset.univ.image f ↔ ∃ x, f x = y := by simp

theorem column_cover : Finset.univ.image columnScaled = (centered 4).offDiag := by
  apply Finset.eq_of_subset_of_card_le
  · apply image_in
    intro u
    obtain ⟨p,n,a,b,v⟩ := columns_valid u.1
    apply Finset.mem_offDiag.mpr
    refine ⟨centered_image (mem_centered.mpr ⟨p,a⟩) _ (slope_ne u),
      centered_image (mem_centered.mpr ⟨n,b⟩) _ (slope_ne u),?_⟩
    intro h
    have e : P u.1 = N u.1 := mount_injective 0 _ (slope_ne u) h
    rw [e,Finset.inter_self,n] at v
    omega
  · rw [Finset.card_image_of_injective _ column_injective,
      Finset.card_univ,colScale_card,Finset.offDiag_card]
    have h := translated_bound 4 (by decide)
    rw [show Nat.choose 11 4 = 330 by decide] at h
    have b : (centered 4).card ≤ 30 := by omega
    have a : (centered 4).card - 1 ≤ 29 := by omega
    have k := Nat.mul_le_mul b a
    rwa [Nat.mul_sub,Nat.mul_one] at k

/-- Recover the short scale separately from the long set. Both opposite
keys and a singleton at the mean are retained when the short layer is a
progression. -/
theorem short_address (Y : Finset F₁₁) (hY : Y.card = 3) :
    ∃ (z : F₁₁) (u : RowScale), mount z (factor u.2) (shortSet u.1) = Y := by
  let z := (∑ y ∈ Y,y)/3
  have hz : (∑ y ∈ Y,y) = (↑(3 : ℕ) : F₁₁)*z := by
    rw [Nat.cast_ofNat]
    exact (mul_div_cancel₀ _ (by decide : (3 : F₁₁) ≠ 0)).symm
  obtain ⟨T,h,e⟩ := shift_to_zero Y hY z hz
  rw [← short_cover] at h
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
  unfold shortScaled at e
  rw [FullSigned.mount_comp,one_mul] at e
  exact ⟨z,u,e⟩

/-- A single scalar for both quartets, in the original even–odd order. -/
theorem column_address (A B : Finset F₁₁) (hA : A.card = 4) (hB : B.card = 4)
    (h : (∑ y ∈ A,y) = ∑ y ∈ B,y) (ne : A ≠ B) :
    ∃ (c : F₁₁) (u : ColScale),
      mount c (factor u.2) (P u.1) = A ∧ mount c (factor u.2) (N u.1) = B := by
  let c := (∑ y ∈ A,y)/4
  have hc : (∑ y ∈ A,y) = (↑(4 : ℕ) : F₁₁)*c := by
    rw [Nat.cast_ofNat]
    exact (mul_div_cancel₀ _ (by decide : (4 : F₁₁) ≠ 0)).symm
  obtain ⟨S,s,p⟩ := shift_to_zero A hA c hc
  obtain ⟨T,t,n⟩ := shift_to_zero B hB c (h.symm.trans hc)
  have hST : S ≠ T := by rintro rfl; exact ne (p.symm.trans n)
  have both : (S,T) ∈ (centered 4).offDiag := Finset.mem_offDiag.mpr ⟨s,t,hST⟩
  rw [← column_cover, image_iff] at both
  obtain ⟨u,he⟩ := both
  unfold columnScaled at he
  have e := Prod.mk.inj he
  rw [← e.1,FullSigned.mount_comp,one_mul] at p
  rw [← e.2,FullSigned.mount_comp,one_mul] at n
  exact ⟨c,u,p,n⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
