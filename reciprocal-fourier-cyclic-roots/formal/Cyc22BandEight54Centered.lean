module

public import Cyc22BandEight64FullSignedScale
public import Mathlib.Data.Finset.Prod

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators
open NoHole64

noncomputable section

local notation "F₁₁" => ZMod 11

/-- This expresses the inverse as the unique affine preimage of an
actual set. It makes no choice of an ordering of its elements. -/
theorem preimage (S : Finset F₁₁) (z d : F₁₁) (hd : d ≠ 0) :
    ∃ X, mount z d X = S := by
  let X := S.image (fun y => (y-z)/d)
  refine ⟨X,?_⟩
  ext y
  unfold X
  rw [mount_mem z d hd,Finset.mem_image]
  constructor
  · rintro ⟨x,hx,h⟩
    have e := congrArg (fun t : F₁₁ => t*d + z) h
    change (x-z)/d*d+z = (y-z)/d*d+z at e
    rw [div_mul_cancel₀ _ hd,div_mul_cancel₀ _ hd,sub_add_cancel,sub_add_cancel] at e
    rwa [← e]
  · exact fun hy => ⟨y,hy,rfl⟩

theorem affine_sum (S : Finset F₁₁) (z d : F₁₁) (hd : d ≠ 0) :
    (∑ y ∈ mount z d S,y) = S.card*z + d*(∑ y ∈ S,y) := by
  have hi : Function.Injective (fun y : F₁₁ => z+d*y) :=
    fun _ _ h => mul_left_cancel₀ hd (add_left_cancel h)
  rw [mount,Finset.sum_image hi.injOn,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,Finset.mul_sum]

/-- Subsets of the prescribed size with vanishing sum modulo eleven. -/
@[expose] def centered (n : ℕ) : Finset (Finset F₁₁) :=
  ((Finset.univ : Finset F₁₁).powersetCard n).filter fun S => (∑ y ∈ S,y) = 0

theorem mem_centered {S : Finset F₁₁} {n : ℕ} :
    S ∈ centered n ↔ S.card = n ∧ (∑ y ∈ S,y) = 0 := by
  simp only [centered,Finset.mem_filter,Finset.mem_powersetCard,
    Finset.subset_univ,true_and]

theorem centered_image {S : Finset F₁₁} {n : ℕ} (h : S ∈ centered n)
    (d : F₁₁) (hd : d ≠ 0) : mount 0 d S ∈ centered n := by
  obtain ⟨hc,hs⟩ := mem_centered.mp h
  rw [mem_centered,mount_card _ _ hd,affine_sum _ _ _ hd,hc,hs,mul_zero,mul_zero,add_zero]
  exact ⟨rfl,rfl⟩

theorem shifted_centered {S : Finset F₁₁} {n : ℕ} (h : S ∈ centered n) (z : F₁₁) :
    (∑ y ∈ mount z 1 S,y) = n*z := by
  obtain ⟨hc,hs⟩ := mem_centered.mp h
  rw [affine_sum _ _ _ one_ne_zero,hc,hs,mul_zero,add_zero]

theorem shift_to_zero {n : ℕ} (S : Finset F₁₁) (h : S.card = n) (z : F₁₁)
    (hz : (∑ y ∈ S,y) = n*z) : ∃ T ∈ centered n, mount z 1 T = S := by
  obtain ⟨T,e⟩ := preimage S z 1 one_ne_zero
  rw [← e,mount_card _ _ one_ne_zero] at h
  rw [← e,affine_sum _ _ _ one_ne_zero,h,one_mul] at hz
  exact ⟨T,mem_centered.mpr ⟨h,add_left_cancel (hz.trans (add_zero _).symm)⟩,e⟩

/-- Translate every centered set to all possible means. This gives an
upper bound for the exact ambient dictionary; no orbit size is guessed. -/
theorem translated_bound (n : ℕ) (hn : (n : F₁₁) ≠ 0) :
    (centered n).card * 11 ≤ Nat.choose 11 n := by
  let D := centered n ×ˢ (Finset.univ : Finset F₁₁)
  let f (w : Finset F₁₁ × F₁₁) := mount w.2 1 w.1
  have inj : Set.InjOn f D := by
    rintro ⟨A,z⟩ hA ⟨B,w⟩ hB e
    have a : A ∈ centered n := (Finset.mem_product.mp hA).1
    have b : B ∈ centered n := (Finset.mem_product.mp hB).1
    change mount z 1 A = mount w 1 B at e
    have m := shifted_centered a z
    rw [e,shifted_centered b w] at m
    have eq : w = z := mul_left_cancel₀ hn m
    subst w
    exact Prod.ext (mount_injective _ _ one_ne_zero e) rfl
  have sub : D.image f ⊆ (Finset.univ : Finset F₁₁).powersetCard n := by
    intro S h
    obtain ⟨⟨A,z⟩,ha,rfl⟩ := Finset.mem_image.mp h
    have a : A ∈ centered n := (Finset.mem_product.mp ha).1
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩
    exact (mount_card _ _ one_ne_zero A).trans (mem_centered.mp a).1
  have size := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,Finset.card_powersetCard] at size
  unfold D at size
  rw [Finset.card_product,
    Finset.card_univ,ZMod.card] at size
  exact size

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
