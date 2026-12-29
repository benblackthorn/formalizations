module

public import Cyc22IntegralLeadingFace

/-! Scale a nonzero difference up to sign by the actual order-five subgroup. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open AdjFold.EvenCenter

private theorem fifth_slope (a : ZMod 5) : slope a ^ 5 = 1 := by
  exact (by decide : ∀ a, slope a ^ 5 = 1) a

private theorem positive_negative (a b : ZMod 5) : slope a ≠ -slope b := by
  intro h
  have he := fifth_slope a
  rw [h, show (-slope b) ^ 5 = -(slope b ^ 5) by ring, fifth_slope] at he
  exact (show (-1 : F) ≠ 1 by decide) he

theorem scale_unit {x : F} (hx : x ≠ 0) :
    ∃ a : ZMod 5, slope a * x = 1 ∨ slope a * x = -1 := by
  let f := fun a : ZMod 5 => slope a * x
  let g := fun a : ZMod 5 => -(slope a) * x
  let S := Finset.univ.image f
  let T := Finset.univ.image g
  have hf : Function.Injective f := fun _ _ h => slope_injective (mul_right_cancel₀ hx h)
  have hg : Function.Injective g := fun _ _ h =>
    slope_injective (neg_injective (mul_right_cancel₀ hx h))
  have hd : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro y hs ht
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, _, h⟩ := Finset.mem_image.mp ht
    exact positive_negative a b (mul_right_cancel₀ hx h.symm)
  have hc : (S ∪ T).card = 10 := by
    rw [Finset.card_union_of_disjoint hd]
    dsimp [S, T]
    rw [Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ hg,
      Finset.card_univ, ZMod.card]
  have he : S ∪ T = Finset.univ.erase 0 := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rcases Finset.mem_union.mp hy with hs | ht
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
        exact mul_ne_zero (slope_ne a) hx
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
        exact mul_ne_zero (neg_ne_zero.mpr (slope_ne a)) hx
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, hc]
  have ho : (1 : F) ∈ S ∪ T := by
    rw [he]
    exact Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
  rcases Finset.mem_union.mp ho with hs | ht
  · obtain ⟨a, _, h⟩ := Finset.mem_image.mp hs
    exact ⟨a, Or.inl h⟩
  · obtain ⟨a, _, h⟩ := Finset.mem_image.mp ht
    refine ⟨a, Or.inr ?_⟩
    change -slope a * x = 1 at h
    linear_combination -h

theorem scale_pair {x y : F} (hne : x ≠ y) :
    ∃ (a : ZMod 5) (z : F),
      (slope a * x = z + 1 ∧ slope a * y = z - 1) ∨
      (slope a * x = z - 1 ∧ slope a * y = z + 1) := by
  have ht : (2 : F) ≠ 0 := by decide
  obtain ⟨a, e⟩ := scale_unit (div_ne_zero (sub_ne_zero.mpr hne) ht)
  simp only [← mul_div_assoc] at e
  rcases e with e | e
  · have h := (div_eq_iff ht).mp e
    refine ⟨a, slope a * y + 1, Or.inl ⟨?_, ?_⟩⟩
    · linear_combination h
    · ring
  · have h := (div_eq_iff ht).mp e
    refine ⟨a, slope a * y - 1, Or.inr ⟨?_, ?_⟩⟩
    · linear_combination h
    · ring

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
