module

public import ConductorDescent.Applications.TwinWords
public import ConductorDescent.Applications.TwinFrame

/-!
# Alignment of the masks on the two low words

The carry and inner skew come from the aligned equations.
For the outer skew, interchange the two positions in the
right row before applying the reflection.
-/

public section

namespace ConductorDescent.Twin

open Triples

/-- Low-word data in the four-against-fourteen case. -/
structure Low (u v : ResidueWord) (s : CyclicTime 29) : Prop where
  left : occupiedResidues u = {0, 1, 2, 3}
  right : occupiedResidues v = {0, 1, 2, 3}
  four : (residueMask u 0).card = 4
  fourteen : (residueMask v 0).card = 14
  first : (residueMask u 1).card = 5
  second : (residueMask v 1).card = 5
  matchOne : (residueMask u 1).image (fun j => s * j⁻¹) = residueMask v 1
  sizes : (residueMask u 2).card = 5 ∨ (residueMask u 2).card = 10 ∨ (residueMask u 2).card = 15
  third : (residueMask v 2).card = 5
  last : (residueMask v 3).card = 5
  tests : LiftTests u v

variable {u v : ResidueWord} {s : CyclicTime 29}

theorem Low.same (h : Low u v s) : places (reflected s v) 1 = places u 1 := by
  have he := congrArg word (align_masks h.matchOne)
  rw [word_reflected, word_mask] at he
  ext i
  have hx (L : Part) : i ∈ L ↔ ink L i = 1 := by
    by_cases hi : i ∈ L <;> simp [ink, hi]
    decide
  rw [hx, he, ← hx]

private theorem right_skew (v : ResidueWord) (s t : CyclicTime 29) :
    skew (mask v 0) (mask v 3) t =
      skew (reflected s (mask v 3)) (reflected s (mask v 0)) t := by
  rw [skew, skew, cross_reflected, cross_reflected]

theorem Low.aligned (h : Low u v s) :
    Aligned (places u 0) (places u 1) (places u 2)
      (places (reflected s v) 2) (places (reflected s v) 3) := by
  have he := linked_equations h.tests h.left h.right h.four h.fourteen h.first h.second h.matchOne
  have hu := missing_four h.left
  have hv := missing_four h.right
  have hw : ∀ i, reflected s v i ≠ 4 := fun _ => hv _
  constructor
  · rw [places_card, h.four]
  · rw [places_card, h.first]
  · rw [places_card]
    exact h.sizes
  · rw [reflected_card, h.third]
  · rw [reflected_card, h.last]
  · exact apart _ (by decide)
  · rw [← h.same]
    exact apart _ (by decide)
  · exact Finset.disjoint_union_left.mpr ⟨apart _ (by decide), apart _ (by decide)⟩
  · rw [← h.same]
    exact Finset.disjoint_union_left.mpr ⟨apart _ (by decide), apart _ (by decide)⟩
  · intro t
    have hx := (he (Multiplicative.ofAdd t)).1
    rw [word_skew, word_sub, word_mask, word_mask, word_reflected] at hx
    exact hx
  · intro t
    have hx := h.tests.lags.outer hu hv (Multiplicative.ofAdd t)
    rw [right_skew v s, word_skew, word_skew, word_mask, word_mask, word_reflected,
      word_reflected, complement hu 3 0 (by decide), complement hw 0 3 (by decide), h.same] at hx
    exact hx
  intro t
  have hx := (he (Multiplicative.ofAdd t)).2
  simp only [word_cross, word_lower, word_mask, word_upper hv, word_reflected] at hx
  exact hx

end ConductorDescent.Twin
