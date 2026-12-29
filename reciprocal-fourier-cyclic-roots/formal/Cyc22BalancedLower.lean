module

public import Cyc22SevenSlices
public import Cyc22BalancedCodes
public import Cyc22BalancedCofactor
import Cyc22SquareSlack

/-!
# The one-overlap constructive lower bound on the original ordered filter
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Balanced

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem belongs (q : C22ProjectiveRoot) (y k z l : F) (ε : Fin 2)
    (hk : k ≠ 0) (hl : l ≠ 0) : (rows y k, cols z l ε) ∈ balancedOne q := by
  obtain ⟨hu,hm,hd⟩ := row_sizes y hk
  obtain ⟨hv,hn,he⟩ := col_sizes z hl ε
  have hf : Fits (rows y k, cols z l ε) := by
    simp [Fits, hm, hd, hn, he, hv]
  rw [balancedOne, Finset.mem_filter]
  refine ⟨?_,hm,hd⟩
  rw [positiveSites, Finset.mem_filter]
  exact ⟨mem_shape.mpr ⟨hu,hv⟩,hf,positive q y k z l ε hk hl⟩

theorem lower_inclusion (q : C22ProjectiveRoot) :
    codes.image realize ⊆ balancedOne q := by
  intro p hp
  obtain ⟨⟨y,k,z,l,ε⟩,hc,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hk,hl⟩ := in_codes.mp hc
  exact belongs q y k z l ε hk hl

/-- Genuine lower bound: both the actual signed loss and injectivity are proved. -/
theorem lower (q : C22ProjectiveRoot) : 24200 ≤ (balancedOne q).card := by
  rw [← image_count]
  exact Finset.card_le_card (lower_inclusion q)

/-- The remaining input is a labelled representation of every positive member.
It does not say that a profile bound by itself is attained. -/
abbrev Exhausts (q : C22ProjectiveRoot) : Prop :=
  ∀ {U V : Shore}, (U,V) ∈ balancedOne q →
    ∃ y k z l : F, ∃ ε : Fin 2, k ≠ 0 ∧ l ≠ 0 ∧ U = rows y k ∧ V = cols z l ε

theorem one_exact_iff (q : C22ProjectiveRoot) :
    (balancedOne q).card = 24200 ↔ Exhausts q := by
  constructor
  · intro h
    have eq : codes.image realize = balancedOne q :=
      Finset.eq_of_subset_of_card_le (lower_inclusion q) (by rw [image_count,h])
    intro U V hv
    rw [← eq] at hv
    obtain ⟨⟨y,k,z,l,ε⟩,hc,he⟩ := Finset.mem_image.mp hv
    obtain ⟨hk,hl⟩ := in_codes.mp hc
    change (rows y k, cols z l ε) = (U,V) at he
    obtain ⟨hu,hv'⟩ := Prod.mk.inj he
    exact ⟨y,k,z,l,ε,hk,hl,hu.symm,hv'.symm⟩
  · intro h
    have hi : balancedOne q ⊆ codes.image realize := by
      rintro ⟨U,V⟩ hp
      obtain ⟨y,k,z,l,ε,hk,hl,rfl,rfl⟩ := h hp
      exact Finset.mem_image.mpr ⟨(y,k,z,l,ε), in_codes.mpr ⟨hk,hl⟩, rfl⟩
    have he : balancedOne q = codes.image realize := by
      apply Finset.ext
      exact fun _ => ⟨fun hx => hi hx, fun hx => lower_inclusion q hx⟩
    rw [he, image_count]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Balanced
end
