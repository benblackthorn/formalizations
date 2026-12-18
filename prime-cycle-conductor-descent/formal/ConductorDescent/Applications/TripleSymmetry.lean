module

public import ConductorDescent.Applications.TripleCards
import ConductorDescent.Applications.SkewTests

/-!
# Isolating the two skews

The three-term skew test on the compact row is identically
zero. On the opposite triple it keeps just the skew between
its two extreme parts. Applying the same test after doubling
the digits reverses the roles.
-/

public section

namespace ConductorDescent.Triples

variable {u v : ResidueWord}

private theorem near_zero (h : Inside u 1) (t : CyclicTime 29) : threeSkews u t = 0 := by
  have hx (i) : u i ≠ 2 ∧ u i ≠ 3 :=
    (by decide : ∀ x : ZMod 5, Arc 1 x → x ≠ 2 ∧ x ≠ 3) _ (h i)
  simp [threeSkews, skew, cross, mask, fun i => (hx i).1, fun i => (hx i).2]

private theorem far_skew (h : Inside u 2) (t : ZMod 29) :
    threeSkews u (Multiplicative.ofAdd t) =
      edge (places u 2) (places u (-2)) t - edge (places u (-2)) (places u 2) t := by
  have hx (i) : u i ≠ 1 ∧ u i ≠ 4 :=
    (by decide : ∀ x : ZMod 5, Arc 2 x → x ≠ 1 ∧ x ≠ 4) _ (h i)
  rw [places_edge, places_edge, show -(2 : ZMod 5) = 3 by decide]
  simp [threeSkews, skew, cross, mask, fun i => (hx i).1, fun i => (hx i).2]

theorem extreme_edges (h : LagTests u v) (hu : Inside u 1) (hv : Inside v 2) :
    Balanced (places u 1) (places u (-1)) ∧ Balanced (places v 2) (places v (-2)) := by
  constructor
  · have hu' : Inside (affineDigits 2 0 u) 2 := fun i =>
      (by decide : ∀ x : ZMod 5, Arc 1 x → Arc 2 (2 * x + 0)) _ (hu i)
    have hv' : Inside (affineDigits 2 0 v) 1 := fun i =>
      (by decide : ∀ x : ZMod 5, Arc 2 x → Arc 1 (2 * x + 0)) _ (hv i)
    intro t
    have he := (h.affine 2 0 0).three (Multiplicative.ofAdd t)
    have h₁ : places (affineDigits 2 0 u) 2 = places u 1 := by
      simpa only [mul_one, add_zero] using places_affine (by decide : (2 : ZMod 5) ≠ 0) 0 1 u
    have h₂ : places (affineDigits 2 0 u) (-2) = places u (-1) := by
      simpa only [mul_neg, mul_one, add_zero] using
        places_affine (by decide : (2 : ZMod 5) ≠ 0) 0 (-1) u
    rw [near_zero hv', add_zero, far_skew hu', h₁, h₂] at he
    exact sub_eq_zero.mp he
  intro t
  have he := h.three (Multiplicative.ofAdd t)
  rw [near_zero hu, zero_add, far_skew hv] at he
  exact sub_eq_zero.mp he

end ConductorDescent.Triples
