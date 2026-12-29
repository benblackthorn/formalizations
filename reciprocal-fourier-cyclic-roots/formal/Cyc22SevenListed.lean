module

public import Cyc22SevenShape
public import Cyc22SevenDigits

/-!
# The nine individual membership indicators are lossless
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The displayed physical coordinates, not an existential ordering. -/
@[expose] def listed : Finset F := {0,2,-2,3,-3,4,-4,5,-5}

/-- Nine distinct sites, with the two actual normalization holes left out. -/
theorem list_live : listed = live := by
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    rw [live_iff]
    simp only [listed, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hl : live.card = 9 := by
    rw [live, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
      show ({1,-1} : Finset F).card = 2 by decide]
  exact le_of_eq (hl.trans (show listed.card = 9 by decide).symm)

/-- Occupy a label or not; there is no restriction on signs paired by negation. -/
@[expose] def hit (E : Finset F) (r : F) : Nat := if r ∈ E then 1 else 0

/-- Record all sites in the same order used by the scalar argument. -/
@[expose] def digits (E : Finset F) : Digits :=
  ⟨hit E 0, hit E 2, hit E (-2), hit E 3, hit E (-3),
   hit E 4, hit E (-4), hit E 5, hit E (-5)⟩

/-- Occupancy bounds are automatic. -/
theorem digits_small (E : Finset F) : (digits E).small := by
  have h (r : F) : hit E r ≤ 1 := by by_cases hr : r ∈ E <;> simp [hit, hr]
  exact ⟨h 0, h 2, h (-2), h 3, h (-3), h 4, h (-4), h 5, h (-5)⟩

/-- Equal indicators determine the sets, not merely their sizes or signed counts. -/
theorem digits_injective {E D : Finset F} (hE : E ⊆ live) (hD : D ⊆ live)
    (he : digits E = digits D) : E = D := by
  ext r
  by_cases hr : r ∈ live
  · have h : hit E r = hit D r := by
      rw [← list_live] at hr
      simp only [listed, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact congrArg Digits.z he
      · exact congrArg Digits.a he
      · exact congrArg Digits.b he
      · exact congrArg Digits.c he
      · exact congrArg Digits.d he
      · exact congrArg Digits.e he
      · exact congrArg Digits.f he
      · exact congrArg Digits.g he
      · exact congrArg Digits.h he
    have one (S : Finset F) : hit S r = 1 ↔ r ∈ S := by
      by_cases hx : r ∈ S <;> simp [hit, hx]
    rw [← one E, ← one D, h]
  exact ⟨fun he' => (hr (hE he')).elim, fun hd' => (hr (hD hd')).elim⟩

/-- Expand only the fixed coordinate basis. -/
theorem nine_sum {R : Type*} [AddCommMonoid R] (f : F → R) :
    (∑ i ∈ live, f i) = f 0 + (f 2 + (f (-2) + (f 3 + (f (-3) +
      (f 4 + (f (-4) + (f 5 + f (-5)))))))) := by
  rw [← list_live, listed,
    Finset.sum_insert (show (0 : F) ∉ ({2,-2,3,-3,4,-4,5,-5} : Finset F) by decide),
    Finset.sum_insert (show (2 : F) ∉ ({-2,3,-3,4,-4,5,-5} : Finset F) by decide),
    Finset.sum_insert (show (-2 : F) ∉ ({3,-3,4,-4,5,-5} : Finset F) by decide),
    Finset.sum_insert (show (3 : F) ∉ ({-3,4,-4,5,-5} : Finset F) by decide),
    Finset.sum_insert (show (-3 : F) ∉ ({4,-4,5,-5} : Finset F) by decide),
    Finset.sum_insert (show (4 : F) ∉ ({-4,5,-5} : Finset F) by decide),
    Finset.sum_insert (show (-4 : F) ∉ ({5,-5} : Finset F) by decide),
    Finset.sum_insert (show (5 : F) ∉ ({-5} : Finset F) by decide),
    Finset.sum_singleton]

private theorem restrict_live {E : Finset F} (hE : E ⊆ live) :
    live.filter (fun i => i ∈ E) = E := by
  ext i
  rw [Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨hE h, h⟩⟩

/-- The sum of the nine indicators is the cardinality. -/
theorem digits_size {E : Finset F} (hE : E ⊆ live) : (digits E).size = E.card := by
  have hs : (∑ i ∈ live, hit E i) = E.card := by
    calc
      _ = ∑ _ ∈ live.filter (fun i => i ∈ E), (1 : Nat) := by
        simp only [Finset.sum_filter, hit]
      _ = _ := by rw [restrict_live hE]; simp
  rw [← hs, nine_sum]
  simp only [Digits.size, digits, add_assoc]

/-- Restrict by the actual labels before reducing modulo eleven. -/
theorem weighted_sum {E : Finset F} (hE : E ⊆ live) (f : F → F) :
    (∑ i ∈ E, f i) = ∑ i ∈ live, (hit E i : F) * f i := by
  calc
    _ = ∑ i ∈ live.filter (fun r => r ∈ E), f i := by rw [restrict_live hE]
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i ∈ E <;> simp [h, hit]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
