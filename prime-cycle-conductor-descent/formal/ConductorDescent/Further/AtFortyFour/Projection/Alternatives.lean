module

public import ConductorDescent.Further.AtFortyFour.Projection.Isolate
public import ConductorDescent.Further.AtFortyFour.Lifts.Pairs

/-!
# The last choice of difference modulo nine

The two colours either occupy only two nonzero levels together,
or give an isolated cell against zero, or give an isolated pair
of opposite cells. Each of the four fibre anchors has three possible lifts.
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift

/-- Combine the first digit `w` and the next digit `h` as `w + 3h` modulo nine. -/
@[expose]
def tag (w h : ZMod 3) : Nine := (w.val : Nine) + 3*h.val

/-- Lift the four mask labels to exponents modulo nine using the chosen second digits. -/
@[expose]
def levels (p : Case) (u : I → ZMod 3) : Heights := fun c => tag (signs p c) (u c)

/-- Identify the layouts treated by pairing fibres along a period of order two. -/
@[expose]
def twins (k : Bool) (p : Case) : Bool := if k then decide (5 ≤ p.val) else decide (p.val < 2)

/-- The displacement to the paired fibre, or zero when each fibre is treated separately. -/
@[expose]
def step (k : Bool) (p : Case) : I := if twins k p then (if k then 2 else 1) else 0

/-- The residue modulo nine has nonzero first digit modulo three. -/
@[expose]
def active (s : Nine) : Prop := (s.val : ZMod 3) ≠ 0

instance (s : Nine) : Decidable (active s) := by unfold active; infer_instance

theorem of_active {s : Nine} (h : active s) : Active 3 s := by
  intro a ha e
  subst s
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr ha
  rw [active, ZMod.val_natCast, first_mod, eq] at h
  exact h rfl

/-- The four listed heights use just two values whose difference is active. -/
abbrev Simple (a : Heights) :=
  ∃ y, active (a 0 - a y) ∧ ∀ i, a i = a 0 ∨ a i = a y

/-- An active difference isolates a moving cell against zero or two cells with opposite moving
exponents. -/
abbrev Isolated (k : Bool) (t : I) (a : Heights) :=
  ∃ x, (active (a x) ∧ only k t a x x (a x) (a x) false) ∨
    ∃ y, a y = -a x ∧ active (a x - a y) ∧ only k t a x y (a x) (a x - a y) true

/-- Every choice of the four second digits gives two levels or an isolated product for this
layout. -/
abbrev Test (k : Bool) (t : I) (p : Case) :=
  ∀ a b c d : ZMod 3, Simple (levels p ![a,b,c,d]) ∨ Isolated k t (levels p ![a,b,c,d])

private theorem cyclic_adjacent : Test true 0 0 := by decide +kernel
private theorem cyclic_alternating : Test true 0 4 := by decide +kernel
private theorem cyclic_paired : Test true 2 4 := by decide +kernel
private theorem klein_paired : Test false 1 0 := by decide +kernel
private theorem klein_plain : Test false 0 0 := by decide +kernel

private theorem tests (k : Bool) (p : Case) (use : Used k p) : Test k (step k p) p := by
  cases k <;> fin_cases p
  · exact klein_paired
  · exact klein_paired
  · exact klein_plain
  · exact absurd use (by decide)
  · exact absurd use (by decide)
  · exact absurd use (by decide)
  · exact absurd use (by decide)
  · exact cyclic_adjacent
  · exact cyclic_adjacent
  · exact cyclic_adjacent
  · exact cyclic_adjacent
  · exact cyclic_alternating
  · exact cyclic_paired
  · exact cyclic_paired

theorem alternatives (k : Bool) (p : Case) (use : Used k p) (u : I → ZMod 3) :
    Simple (levels p u) ∨ Isolated k (step k p) (levels p u) := by
  have eq : ![u 0,u 1,u 2,u 3] = u := by funext i; fin_cases i <;> rfl
  have z := tests k p use (u 0) (u 1) (u 2) (u 3)
  rw [eq] at z
  exact z

end Lift

end ConductorDescent.FortyFour
