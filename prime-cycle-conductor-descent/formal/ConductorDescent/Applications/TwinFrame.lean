module

public import ConductorDescent.Applications.TwinSkew
import ConductorDescent.Applications.TwinAffine

/-!
# One common five-set in the linked frame

The first row has masks D, A, X in positions zero, one,
two. In the reflected row the masks at one, two, three are
A, Z, W. Both tests below retain the reflected orientation.
-/

public section

namespace ConductorDescent.Twin

open Triples

/-- Conditions on the five masks after the common reflection. -/
structure Aligned (D A X Z W : Part) : Prop where
  four : D.card = 4
  five : A.card = 5
  sizes : X.card = 5 ∨ X.card = 10 ∨ X.card = 15
  right : Z.card = 5
  last : W.card = 5
  first : Disjoint A X
  second : Disjoint A Z
  leftFree : Disjoint (A ∪ X) D
  rightFree : Disjoint (A ∪ Z) W
  inner : ∀ t, delta (ink A) (ink X - ink Z) t = 0
  outer : ∀ t, delta (ink D) (1 - (ink A + ink X) - ink D) t +
    delta (ink W) (1 - (ink A + ink Z) - ink W) t = 0
  carry : ∀ t, norm (ink Z + ink W) t = 9 - norm (ink D + ink A) t -
    corr (ink A) (ink X) t - corr (ink Z) (ink A) t

variable {D A X Z W : Part}

theorem Aligned.unequal (h : Aligned D A X Z W) : X ≠ Z := by
  rintro rfl
  have hL : (A ∪ X).card = 10 := by rw [Finset.card_union_of_disjoint h.first, h.five, h.right]
  have hr := from_skew h.first h.leftFree h.rightFree h.four h.last h.outer
  refine no_signs hL hr (simple_signs h.first) (difference D W) (signs_size h.four h.last).2 ?_
  intro t
  rw [weighted, ink_union h.first]
  exact from_carry (h.carry t)

end ConductorDescent.Twin
