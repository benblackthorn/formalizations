module

public import Cyc22PaleySixProduct
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

private theorem six_fibres : ∀ t : F,
    (Finset.univ.filter fun v : F => v^6 = t^6).card ≤ 2 := by decide

/-- Even allowing the zero site for free cannot give a constant
spectrum on four distinct arguments. -/
theorem no_six_fibre {w : ℂ} (hw : IsPrimitiveRoot w 11)
    {P N S : Keys} (hp : P.card = 6) (ha : Disjoint P N) (hn : 0 ∉ P)
    (hs : S.card = 4) (he : ∀ t ∈ S, ∀ u ∈ S, spectrum w P N t = spectrum w P N u) :
    False := by
  have h₃ : 3 ≤ (S.erase 0).card := by
    by_cases h : (0 : F) ∈ S
    · rw [Finset.card_erase_of_mem h,hs]
    · rw [Finset.erase_eq_of_notMem h,hs]
      decide
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < (S.erase 0).card by omega)
  obtain ⟨ht₀,ht₁⟩ := Finset.mem_erase.mp ht
  have hi : S.erase 0 ⊆ Finset.univ.filter fun v : F => v^6 = t^6 := by
    intro u hu
    obtain ⟨hu₀,hu₁⟩ := Finset.mem_erase.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sixth_at_collision hw hp ha hn
      hu₀ ht₀ (he u hu₁ t ht₁)⟩
  have hr := (Finset.card_le_card hi).trans (six_fibres t)
  omega

theorem centred_apart (h : F) {C D : Keys} (ha : Disjoint C D) :
    Disjoint (recentre h C) (recentre h D) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨v,hv,hv'⟩ := Finset.mem_image.mp hj
  have he : v = u := by simpa only [sub_add_cancel] using congrArg (fun k => k+h) hv'
  exact Finset.disjoint_left.mp ha hu (he ▸ hv)

theorem centred_size (h : F) (C : Keys) : (recentre h C).card = C.card := by
  rw [← unshift_card h (recentre h C),unshift_recentre]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
