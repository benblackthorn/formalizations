module

import Cyc22DigitsLabelCentralFlatSynthesis
public import Cyc22CenteredPrice

/-! Only two free frequencies remain after the exclusive minus point is fixed. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
namespace Upper

open CentralFold EightField.NoSpare

/-- A support of size nine has an honest two-point complement. -/
theorem missing_pair {I : Keys} (hi : I.card = 9) :
    ∃ a b : F, a ≠ b ∧ a ∉ I ∧ b ∉ I ∧ ∀ t, t ∉ I → t = a ∨ t = b := by
  have htwo : (Finset.univ \ I).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, hi]
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp htwo
  have heq (t : F) : t ∉ I ↔ t = a ∨ t = b := by
    have h : t ∈ Finset.univ \ I ↔ t = a ∨ t = b := by
      rw [he, Finset.mem_insert, Finset.mem_singleton]
    simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using h
  exact ⟨a, b, hab, (heq a).mpr (Or.inl rfl), (heq b).mpr (Or.inr rfl),
    fun t => (heq t).mp⟩

theorem inverse_three (q : C22ProjectiveRoot) (S : Signal) {x u v : F}
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (hs : Within {x, u, v} (ft q S)) (a : F) (ha : S a = 0) :
    ft q S x * wave q a x + ft q S u * wave q a u + ft q S v * wave q a v = 0 := by
  have he := synth_ft q S a
  rw [ha, mul_zero] at he
  let f : F → ℂ := fun t => ft q S t * wave q a t
  change ∑ t : F, f t = 0 at he
  have hsmall : ∑ t ∈ ({x, u, v} : Keys), f t = 0 := by
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ _) ?_) he
    intro t _ ht
    have hz : ft q S t = 0 := by
      by_contra hn
      exact ht (hs t hn)
    exact show ft q S t * wave q a t = 0 by rw [hz, zero_mul]
  have hx : x ∉ ({u, v} : Keys) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using And.intro hxu hxv
  have hu : u ∉ ({v} : Keys) := by simpa only [Finset.mem_singleton] using huv
  rw [Finset.sum_insert hx, Finset.sum_insert hu, Finset.sum_singleton, ← add_assoc] at hsmall
  exact hsmall

theorem three_cost (q : C22ProjectiveRoot) (S : Signal) {x u v a b : F}
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (hs : Within {x, u, v} (ft q S)) (ha : S a = 0) (hb : S b = 0) (t : F) :
    Cost q (ft q S x) (det q a b u v * ft q S t) := by
  have ea := inverse_three q S hxu hxv huv hs a ha
  have eb := inverse_three q S hxu hxv huv hs b hb
  by_cases hx : t = x
  · rw [hx, mul_comm]
    exact cost_det _ _ _ _ _ _
  by_cases hu : t = u
  · have e : det q a b u v * ft q S u = ft q S x * det q a b v x := by
      unfold det
      linear_combination wave q b v * ea - wave q a v * eb
    rw [hu, e]
    exact cost_det _ _ _ _ _ _
  by_cases hv : t = v
  · have e : det q a b u v * ft q S v = ft q S x * det q a b x u := by
      unfold det
      linear_combination wave q a u * eb - wave q b u * ea
    rw [hv, e]
    exact cost_det _ _ _ _ _ _
  have hz : ft q S t = 0 := by
    by_contra hn
    have hm := hs t hn
    simp only [Finset.mem_insert, Finset.mem_singleton, hx, hu, hv, or_self] at hm
  rw [hz, mul_zero]
  exact cost_zero _ _

end Upper
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
