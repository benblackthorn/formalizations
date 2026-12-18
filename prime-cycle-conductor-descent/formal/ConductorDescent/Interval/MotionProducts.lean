module

public import ConductorDescent.Interval.MotionCombine
import ConductorDescent.Interval.LabelsMass

/-!
# Products after removing a rotation

Read a slot edge at each corrected occurrence. The corrections read
the edge from the mark to itself, so the same formulas hold there.
-/

public section

namespace ConductorDescent.Interval.Motion

universe u v

open Boundary Finset Labels
open scoped Classical

variable {k p : ℕ} {G : Type u} [Group G] {W V : G → ℂ}
  (A : Marked k p (Fin 3) W) (B : Marked k p (Fin 3) V)
  (S T : Slots p (Fin 3) G)

/-- The slot endpoints of each corrected occurrence. -/
@[expose]
def location (t : G) : Option G ⊕ Option G → Edge :=
  Sum.map (fun i => (i.bind S.slot, i.bind fun x => S.slot (x * t)))
    (fun i => (i.bind T.slot, i.bind fun x => T.slot (x * t)))

theorem old (l : IsRow k W) (r : IsRow k V)
    (a : S.slot = A.slots.slot) (b : T.slot = B.slots.slot)
    (t : G) (i : Option G ⊕ Option G) :
    value (edge (pair A.code B.code) (location S T t i)) = correctedList W V t i ^ p := by
  rw [← direction_value A B l r t i]
  apply congrArg value
  rcases i with (_ | _) | (_ | _) <;> simp [direction, location, edge, pair, a, b, gap]

theorem difference (z : Place → ℤ) (t : G) (i : Option G ⊕ Option G) :
    heightDifference (S.lift (z ∘ Sum.inl), T.lift (z ∘ Sum.inr)) t i =
      edge z (location S T t i) := by
  rcases i with (_ | _) | (_ | _) <;> simp [heightDifference, Slots.lift, edge, location, gap]

omit [Group G] in
private theorem product (hp : p ≠ 0) (hk : k ≠ 0) (z : Fin 3 → Label k)
    (l : IsRow k W) (a : ∀ x, W x = S.letter x * value ((S.slot x).elim 0 z)) (x y : G) :
    W x * star (W y) =
      S.letter x * star (S.letter y) * value (gap z (S.slot x) (S.slot y)) := by
  rw [star_eq_inv hk (l y), star_eq_inv hp (S.alphabet y), a x, a y,
    mul_inv_rev, gap, value_sub, div_eq_mul_inv]
  rw [mul_comm ((value _ : ℂ)⁻¹), mul_mul_mul_comm]

theorem rotated (hp : p ≠ 0) (hk : k ≠ 0) (u : Place → Label k)
    (l : IsRow k W) (r : IsRow k V)
    (a : ∀ x, W x = S.letter x * value ((S.slot x).elim 0 (u ∘ Sum.inl)))
    (b : ∀ x, V x = T.letter x * value ((T.slot x).elim 0 (u ∘ Sum.inr)))
    (t : G) (i : Option G ⊕ Option G) :
    correctedList W V t i = correctedList S.letter T.letter t i *
      value (edge u (location S T t i)) := by
  rcases i with (_ | x) | (_ | x)
  · simp [edge, location, gap, value_zero, correctedList, completedRow]
  · exact product S hp hk _ l a _ _
  · simp [edge, location, gap, value_zero, correctedList, completedRow]
  · exact product T hp hk _ r b _ _

end ConductorDescent.Interval.Motion
