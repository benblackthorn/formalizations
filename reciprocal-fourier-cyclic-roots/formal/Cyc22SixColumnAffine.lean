module

public import Cyc22SixColumnSquare

/-!
# Reversible coordinates on the two omitted physical residues
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- x in the normalized set corresponds to z + l*x in the original one. -/
structure Pull (C D : Finset F) where
  /-- Normalized column grid underlying the original sets. -/
  G : Grid
  /-- Translation from the normalized grid to the original column sets. -/
  z : F
  /-- Nonzero scale from the normalized grid to the original column sets. -/
  l : F
  unit : l ≠ 0
  left : ∀ x : F, x ∈ G.C ↔ z+l*x ∈ C
  right : ∀ x : F, x ∈ G.D ↔ z+l*x ∈ D

private theorem missing {T : Finset F} (ht : T.card = 9) :
    ∃ z l : F, l ≠ 0 ∧ ∀ x : F, z+l*x ∈ T ↔ x ≠ 1 ∧ x ≠ -1 := by
  have hc : (Tᶜ).card = 2 := by rw [Finset.card_compl,ZMod.card,ht]
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (Tᶜ).card by rw [hc]; decide)
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp
    (show ((Tᶜ).erase a).card = 1 by rw [Finset.card_erase_of_mem ha,hc])
  have hne : a ≠ b := by
    have h : b ∈ (Tᶜ).erase a := by rw [hb]; simp
    exact Ne.symm (Finset.mem_erase.mp h).1
  have he : Tᶜ = {a,b} := by rw [← hb,Finset.insert_erase ha]
  let z := 6*(a+b)
  let l := 6*(a-b)
  have hl : l ≠ 0 := mul_ne_zero (by decide) (sub_ne_zero.mpr hne)
  have ea : z+l*1 = a := by
    calc
      _ = 12*a := by unfold z l; ring
      _ = _ := by rw [show (12:F) = 1 by decide,one_mul]
  have eb : z+l*(-1) = b := by
    calc
      _ = 12*b := by unfold z l; ring
      _ = _ := by rw [show (12:F) = 1 by decide,one_mul]
  have inj (x y : F) : z+l*x = z+l*y ↔ x = y :=
    ⟨fun e => mul_left_cancel₀ hl (add_left_cancel e),fun e => by rw [e]⟩
  refine ⟨z,l,hl,?_⟩
  intro x
  have h : z+l*x ∈ Tᶜ ↔ x = 1 ∨ x = -1 := by
    rw [he,Finset.mem_insert,Finset.mem_singleton,← ea,← eb,inj,inj]
  rw [Finset.mem_compl] at h
  simpa only [not_not,not_or] using not_congr h

private noncomputable def pre (z l : F) (T : Finset F) : Finset F :=
  T.image (fun i => l⁻¹*(i-z))

private theorem pre_size (z : F) {l : F} (hl : l ≠ 0) (T : Finset F) :
    (pre z l T).card = T.card := by
  unfold pre
  apply Finset.card_image_of_injective
  intro i j h
  have he : i-z = j-z := mul_left_cancel₀ (inv_ne_zero hl) h
  calc
    i = i-z+z := (sub_add_cancel _ _).symm
    _ = j := by rw [he,sub_add_cancel]

private theorem pre_mem (z : F) {l : F} (hl : l ≠ 0) (T : Finset F) (x : F) :
    x ∈ pre z l T ↔ z+l*x ∈ T := by
  rw [pre,Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [← mul_assoc,mul_inv_cancel₀ hl,one_mul,add_comm,sub_add_cancel]
    exact hi
  · intro hx
    exact ⟨z+l*x,hx,by rw [add_sub_cancel_left,← mul_assoc,inv_mul_cancel₀ hl,one_mul]⟩

theorem pull_exists {C D : Finset F} (hc : C.card = 5) (hd : D.card = 4)
    (ht : (C ∪ D).card = 9) : Nonempty (Pull C D) := by
  obtain ⟨z,l,hl,he⟩ := missing ht
  have eu : pre z l C ∪ pre z l D = pre z l (C ∪ D) := by
    unfold pre
    rw [Finset.image_union]
  have h9 : (pre z l C ∪ pre z l D).card = 9 := by rw [eu,pre_size z hl,ht]
  have heq (x : F) : x ∈ pre z l C ∪ pre z l D ↔ x ≠ 1 ∧ x ≠ -1 := by
    rw [eu,pre_mem z hl,he]
  exact ⟨⟨⟨pre z l C,pre z l D,(pre_size z hl C).trans hc,(pre_size z hl D).trans hd,
    h9,heq⟩,z,l,hl,pre_mem z hl C,pre_mem z hl D⟩⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
end
