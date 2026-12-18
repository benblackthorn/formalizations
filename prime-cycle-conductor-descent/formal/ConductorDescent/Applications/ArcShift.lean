module

public import ConductorDescent.Applications.ArcMirror

/-!
# Two independent operations at parity

Each row can be reflected or translated before the common
rotation. Both operations preserve its contributions and are
commuting involutions on parity arrays.
-/

public section

namespace ConductorDescent.Pentagon.Parity

variable {m : ℕ}

/-- Reflect and translate according to two flags. -/
@[expose]
def shift (u t : Bool) (F : Frame 5 m) : Frame 5 m :=
  roll t.toNat (if u then mirror F else F)

theorem shift_size (u t : Bool) {F : Frame 5 m} (h : Sized F) : Sized (shift u t F) := by
  intro j
  unfold shift roll
  split
  · exact size_mirror h _
  exact h _

theorem shift_parent (hm : m = 2 ∨ m = 4) (u t : Bool) (F : Frame 5 (2*m)) :
    parent (shift u t F) = shift u t (parent F) := by
  have ht : Step t.toNat := by unfold Step; cases t <;> decide
  rw [shift, shift, parent_roll (Or.inr hm) ht]
  split
  · rw [mirror_parent hm]
  rfl

theorem charge_shift [NeZero m] (u t : Bool) (F : Frame 5 m) (j : ZMod m) (d : Digit 5) :
    charge (shift u t F) j d = charge F j d := by
  rw [shift, charge_roll]
  split
  · rw [charge_mirror]
  rfl

theorem good_shift (u t : Bool) {F : Row} (h : Good F) : Good (shift u t F) := by
  refine ⟨shift_size _ _ h.1, ?_⟩
  rw [shift, stock_roll]
  split
  · rw [parity_mirror]
    exact (good_spin 10 h).2
  exact h.2

private theorem commute (F : Row) : mirror (roll 1 F) = roll 1 (mirror F) := by
  funext j d
  rw [mirror, roll, roll, mirror]
  rw [show -j + (↑(1 : ℕ) : ZMod 2) = -(j+1) from (by
    decide : ∀ a : ZMod 2, -a + ↑(1 : ℕ) = -(a+1)) j, Nat.cast_one]

private theorem twice (F : Row) : roll 1 (roll 1 F) = F := by
  funext j
  rw [roll, roll, add_assoc, show ((↑(1 : ℕ) : ZMod 2) + ↑(1 : ℕ)) = 0 by decide, add_zero]

theorem shift_both (u t v w : Bool) (F : Row) :
    shift u t (shift v w F) = shift (u ^^ v) (t ^^ w) F := by
  cases u <;> cases v <;> cases t <;> cases w <;>
    simp [shift, commute, twice, mirror_twice, roll_zero]

theorem shift_twice (u t : Bool) (F : Row) : shift u t (shift u t F) = F := by
  rw [shift_both]
  simp [shift, roll_zero]

end ConductorDescent.Pentagon.Parity
