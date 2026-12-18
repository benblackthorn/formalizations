module

public import ConductorDescent.Applications.DifferenceCounts
import ConductorDescent.Applications.TripleMasks
import Mathlib.Tactic.Ring

/-!
# A small directed difference set fits in a half interval

One difference with at least three representations supplies the
common triple after translating the second mask. The affine
normalization and finite calculation now apply.
-/

public section

namespace ConductorDescent

open DifferenceTests

variable {S T : Finset (ZMod 29)} {d : ZMod 29}

private theorem distinct_sites {u v : ZMod 29 × ZMod 29}
    (hu : u ∈ differenceFibre S T d) (hv : v ∈ differenceFibre S T d) (hne : u ≠ v) :
    u.1 ≠ v.1 := by
  intro he
  have hi := (mem_differenceFibre.mp hu).2.trans (mem_differenceFibre.mp hv).2.symm
  rw [he] at hi
  exact hne (Prod.ext he (sub_right_injective hi))

/-- For block lengths 5 and either 4 or 5, a difference support with at
most the sum of the two lengths fits, after an affine change, in 0 through 14. -/
theorem small_difference_span (hs : S.card = 5) (ht : T.card = 4 ∨ T.card = 5)
    (hl : (differenceSet S T).card ≤ 5 + T.card) :
    InArc (differenceSet S T) := by
  obtain ⟨d, hd⟩ := three_positions hs ht hl
  obtain ⟨r, hr, s, hs', t, ht', hrs, hrt, hst⟩ := Finset.two_lt_card.mp hd
  obtain ⟨a, b, z, ha, hz, he⟩ := normalize _ _ _ (distinct_sites hr hs' hrs)
    (distinct_sites hr ht' hrt) (distinct_sites hs' ht' hst)
  have hi (x : ZMod 29) (hx : x ∈ ({r.1, s.1, t.1} : Finset (ZMod 29))) :
      x ∈ S ∧ x - d ∈ T := by
    have hv (v : ZMod 29 × ZMod 29) (h : v ∈ differenceFibre S T d) :
        v.1 ∈ S ∧ v.1 - d ∈ T := by
      obtain ⟨hp, hh⟩ := mem_differenceFibre.mp h
      rw [← hh, sub_sub_cancel]
      exact hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hv _ hr
    · exact hv _ hs'
    · exact hv _ ht'
  apply common_frame (b := b) (c := a * d + b) hs ht hl ha hz
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (he hw)
    exact Finset.mem_image_of_mem _ (hi x hx).1
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (he hw)
    exact Finset.mem_image.mpr ⟨x - d, (hi x hx).2, by ring⟩

end ConductorDescent
