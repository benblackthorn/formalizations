module

public import ConductorDescent.Applications.LiftTests
public import ConductorDescent.Applications.CrossCorrelation

/-!
# Skew equations on four or five residues

For four residues missing digit four, the two skews between the outer
masks and between the inner masks vanish separately in the pool. A
three-term skew test holds even with five residues.
-/

public section

namespace ConductorDescent

private def edge (i j a b : ZMod 5) : ZMod 5 :=
  (if a = i then 1 else 0) * (if b = j then 1 else 0) -
  (if a = j then 1 else 0) * (if b = i then 1 else 0)

private def high (d : ZMod 5) : ZMod 5 := if d.val ≥ 3 then 1 else 0

private def middle (d : ZMod 5) : ZMod 5 := if d = 2 ∨ d = 3 then 1 else 0

private def weight (d : ZMod 5) : ZMod 5 := if d = 4 then 2 else middle d

private theorem outer_eq (a b : ZMod 5) (ha : a ≠ 4) (hb : b ≠ 4) :
    edge 0 3 a b = -high (a - b) + 1 * borrow a b - 0 + 0 := by
  revert a b
  decide

private theorem inner_eq (a b : ZMod 5) (ha : a ≠ 4) (hb : b ≠ 4) :
    edge 1 2 a b = weight (a - b) + 3 * borrow a b - middle a + middle b := by
  revert a b
  decide

private theorem triple_eq (a b : ZMod 5) :
    edge 1 3 a b + edge 2 3 a b + edge 2 4 a b =
    high (a - b) + 4 * borrow a b - high a + high b := by
  revert a b
  decide

variable {G : Type*} [Group G] [Fintype G] {u v : G → ZMod 5}

private theorem edge_lag (u : G → ZMod 5) (i j : ZMod 5) (t : G) :
    transitions u t (edge i j) = skew (mask u i) (mask u j) t := by
  simp only [transitions, edge, Finset.sum_sub_distrib, skew, cross, mask]

/-- On four letters the skew between the two outer masks vanishes in the pool. -/
theorem LagTests.outer (h : LagTests u v) (hu : ∀ x, u x ≠ 4) (hv : ∀ x, v x ≠ 4)
    (t : G) : skew (mask u 0) (mask u 3) t + skew (mask v 0) (mask v 3) t = 0 := by
  rw [← edge_lag, ← edge_lag]
  exact h.transfer t _ (fun d => -high d) (fun _ => 0) 1 (by decide)
    (fun x y => outer_eq _ _ (hu x) (hu y)) (fun x y => outer_eq _ _ (hv x) (hv y))

/-- On four letters the skew between the two inner masks vanishes in the pool. -/
theorem LagTests.inner (h : LagTests u v) (hu : ∀ x, u x ≠ 4) (hv : ∀ x, v x ≠ 4)
    (t : G) : skew (mask u 1) (mask u 2) t + skew (mask v 1) (mask v 2) t = 0 := by
  rw [← edge_lag, ← edge_lag]
  exact h.transfer t _ weight middle 3 (by decide)
    (fun x y => inner_eq _ _ (hu x) (hu y)) (fun x y => inner_eq _ _ (hv x) (hv y))

/-- The skew combination used to test words of unrestricted width. -/
@[expose]
def threeSkews (u : G → ZMod 5) (t : G) : ZMod 5 :=
  skew (mask u 1) (mask u 3) t + skew (mask u 2) (mask u 3) t + skew (mask u 2) (mask u 4) t

/-- Even when all five digits occur, this combination of three skews vanishes
in the pool. -/
theorem LagTests.three (h : LagTests u v) (t : G) :
    threeSkews u t + threeSkews v t = 0 := by
  let F (a b) := edge 1 3 a b + edge 2 3 a b + edge 2 4 a b
  have he (w : G → ZMod 5) : threeSkews w t = transitions w t F := by
    simp only [threeSkews, ← edge_lag, transitions, F, Finset.sum_add_distrib]
  rw [he, he]
  exact h.transfer t _ high high 4 (by decide)
    (fun _ _ => triple_eq _ _) (fun _ _ => triple_eq _ _)

end ConductorDescent
