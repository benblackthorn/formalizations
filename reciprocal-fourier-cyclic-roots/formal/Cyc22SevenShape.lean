module

public import Cyc22SevenDeletion
public import Cyc22PaleyEightFieldRank
import Cyc22SquareLossBudget
import Cyc22SquareSortedRank

/-!
# Native shape of a seven-majority child
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- All normalized surviving arguments; there is no choice of ordering inside it. -/
@[expose] def live : Finset F := Finset.univ \ ({1,-1} : Finset F)

/-- Exclude just the two holes. -/
theorem live_iff (r : F) : r ∈ live ↔ r ≠ 1 ∧ r ≠ -1 := by
  simp [live]

/-- The actual rank and the three loss bounds force both the distinct column
residues and a minority of size three or four. -/
theorem original_shape (q : C22ProjectiveRoot) (U V : Shore)
    (hc : (U,V) ∈ positiveSites q 8 9) (hu : majority U = 7) :
    U.card = 8 ∧ V.card = 9 ∧ (keys V 0 ∪ keys V 1).card = 9 ∧
      ∃ t : Fin 2, (keys V t).card = 3 ∨ (keys V t).card = 4 := by
  have hr := EightField.nine_rank hc
  rw [positiveSites, Finset.mem_filter] at hc
  have hU : U.card = 8 := (mem_shape.mp hc.1).1
  have hV : V.card = 9 := (mem_shape.mp hc.1).2
  have hm : U.card ≤ V.card := by omega
  obtain ⟨h₁,h₂,h₃⟩ := positive_bounds hm hc.2.1 hc.2.2
  rw [hr, hu] at h₁ h₂
  rw [hr] at h₃
  have su := (split_numbers U).1
  have sv := (split_numbers V).1
  have hv := key_sizes V
  have ht := key_total V
  have hx := key_majority V
  have hv7 : majority V ≤ 7 := by omega
  have hb : bandMinority U = 1 := by omega
  have hb' : 1 ≤ bandMinority V := by omega
  rw [hb, min_eq_right hv7, min_eq_left hb'] at h₁
  have hl : majority V ≤ 6 := by omega
  have hl₀ := (le_max_left _ _).trans (hx.le.trans hl)
  have hl₁ := (le_max_right _ _).trans (hx.le.trans hl)
  refine ⟨hU, hV, by omega, ?_⟩
  by_cases h : (keys V 0).card ≤ 4
  · exact ⟨0, by omega⟩
  · exact ⟨1, by omega⟩

/-- Recover a normalization from the two omitted physical residues. -/
theorem two_holes (V : Shore) (hv : (keys V 0 ∪ keys V 1).card = 9) :
    ∃ z d : F, d ≠ 0 ∧ ∀ r ∈ live, z+d*r ∈ keys V 0 ∪ keys V 1 := by
  let T := keys V 0 ∪ keys V 1
  have ht : (Finset.univ \ T).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
    change 11 - (keys V 0 ∪ keys V 1).card = 2
    rw [hv]
  obtain ⟨p, m, hpm, he⟩ := Finset.card_eq_two.mp ht
  let z := (p+m)/2
  let d := (p-m)/2
  have h2 : (2 : F) ≠ 0 := by decide
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr hpm) h2
  have hp : z+d = p := by
    unfold z d
    rw [← add_div]
    exact (div_eq_iff h2).mpr (by ring)
  have hn : z-d = m := by
    unfold z d
    rw [← sub_div]
    exact (div_eq_iff h2).mpr (by ring)
  refine ⟨z, d, hd, ?_⟩
  intro r hr
  obtain ⟨hrp, hrm⟩ := (live_iff r).mp hr
  by_contra h
  have hx : z+d*r ∈ Finset.univ \ T :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩
  rw [he, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with e | e
  · have eq : z+d*r = z+d*1 := by rw [e, mul_one, hp]
    exact hrp (mul_left_cancel₀ hd (add_left_cancel eq))
  · have eq : z+d*r = z+d*(-1) := by rw [e, mul_neg_one, ← sub_eq_add_neg, hn]
    exact hrm (mul_left_cancel₀ hd (add_left_cancel eq))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
