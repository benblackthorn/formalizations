module

public import ConductorDescent.Applications.AffineTriple
import ConductorDescent.Applications.SharedTriple
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Affine changes of coordinates on two masks

Separate translations and a common dilation preserve the cardinality
of the difference support. An interval bound after the change pulls
back to the same interval bound using the composite affine map.
-/

public section

namespace ConductorDescent.DifferenceTests

variable {a : ZMod 29} {S T : Finset (ZMod 29)}

theorem card_transform (ha : a ≠ 0) (b : ZMod 29) (S : Finset (ZMod 29)) :
    (transform a b S).card = S.card := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact Finset.card_image_of_injective S (fun _ _ h => mul_left_cancel₀ ha (add_right_cancel h))

theorem transform_table (a b c : ZMod 29) (S T : Finset (ZMod 29)) :
    differenceSet (transform a b S) (transform a c T) =
      transform a (b - c) (differenceSet S T) := by
  ext d
  rw [mem_differenceSet]
  constructor
  · rintro ⟨v, hv, u, hu, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨x - y, mem_differenceSet.mpr ⟨y, hy, x, hx, rfl⟩, by ring⟩
  · intro h
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨y, hy, x, hx, rfl⟩ := mem_differenceSet.mp hd
    exact ⟨_, Finset.mem_image_of_mem _ hy, _, Finset.mem_image_of_mem _ hx, by ring⟩

private theorem pull_arc (ha : a ≠ 0) (b : ZMod 29)
    (h : InArc (transform a b S)) : InArc S := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨u, v, hu, he⟩ := h
  refine ⟨u * a, u * b + v, mul_ne_zero hu ha, fun x hx => ?_⟩
  rw [show u * a * x + (u * b + v) = u * (a * x + b) + v by ring]
  exact he _ (Finset.mem_image_of_mem _ hx)

/-- For |S| = 5 and |T| = 4 or 5, a shared affine triple gives the span
bound when there are at most |S| + |T| distinct differences. -/
theorem common_frame (hs : S.card = 5) (ht : T.card = 4 ∨ T.card = 5)
    (hl : (differenceSet S T).card ≤ 5 + T.card)
    {b c z : ZMod 29} (ha : a ≠ 0) (hz : Normal z)
    (hs' : {0, 1, z} ⊆ transform a b S) (ht' : {0, 1, z} ⊆ transform a c T) :
    InArc (differenceSet S T) := by
  have hc := card_transform ha c T
  have hv : (differenceSet (transform a b S) (transform a c T)).card ≤
      5 + (transform a c T).card := by
    rw [transform_table, card_transform ha, hc]
    exact hl
  have hm := shared_triple hz hs' ht' ((card_transform ha b S).trans hs) (hc ▸ ht) hv
  rw [transform_table] at hm
  exact pull_arc ha _ hm

end ConductorDescent.DifferenceTests
