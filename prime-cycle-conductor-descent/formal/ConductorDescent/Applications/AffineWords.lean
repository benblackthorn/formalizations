module

public import ConductorDescent.Applications.LiftTests

/-!
# Affine changes to low digits

Independent translations can move the missing letters of the two rows.
The common multiplier acts on lag differences. Borrows change by a weight
on those differences and a telescoping difference of endpoint carries.
-/

public section

namespace ConductorDescent

variable {G : Type*}

/-- Apply the same affine change to each letter of a word. -/
@[expose]
def affineDigits (k c : ZMod 5) (u : G → ZMod 5) : G → ZMod 5 := fun x => k * u x + c

private def adjustment (k c d : ZMod 5) : ZMod 5 :=
  -(((k.val * d.val + c.val) / 5 : ℕ) : ZMod 5)

private theorem affine_borrow (k c a b : ZMod 5) :
    borrow (k * a + c) (k * b + c) = adjustment k 0 (a - b) +
      k * borrow a b - adjustment k c a + adjustment k c b := by
  revert k c a b
  decide

variable [Group G] [Fintype G]

private theorem transformed_borrow (u : G → ZMod 5) (t : G) (k c : ZMod 5) :
    transitions (affineDigits k c u) t borrow =
      transitions u t (fun a b => adjustment k 0 (a - b)) + k * transitions u t borrow :=
  transitions_telescope u t (fun a b => borrow (k * a + c) (k * b + c))
    (adjustment k 0) (adjustment k c) k (fun _ _ => affine_borrow _ _ _ _)

/-- A common multiplier and independent translations preserve the lag tests. -/
theorem LagTests.affine {u v : G → ZMod 5} (h : LagTests u v) (k c d : ZMod 5) :
    LagTests (affineDigits k c u) (affineDigits k d v) := by
  constructor
  · intro H hH t
    simp only [transitions, affineDigits, add_sub_add_right_eq_sub, ← mul_sub]
    exact h.1 (fun a => H (k * a)) (by rwa [mul_zero]) t
  · intro t
    have ha : ∀ i, adjustment i 0 0 = 0 := by decide
    rw [transformed_borrow, transformed_borrow, add_add_add_comm,
      h.1 (adjustment k 0) (ha k), ← mul_add, h.2, mul_zero, add_zero]

end ConductorDescent
