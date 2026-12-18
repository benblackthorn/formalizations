module

public import ConductorDescent.Applications.PentagonTrail

/-!
# Independent translations of columns

At each refinement a translation by the parent period swaps
the two new halves. This preserves all coarser columns, and
the same translation can be made on the finer arrays.
-/

public section

namespace ConductorDescent.Pentagon

variable {q m : ℕ}

/-- Translate a time array by a natural number of columns. -/
@[expose]
def roll (n : ℕ) (F : Frame q m) : Frame q m := fun j => F (j+n)

/-- Translations used to order the children at the three stages. -/
@[expose]
def Step (n : ℕ) : Prop := n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4

theorem roll_zero (F : Frame q m) : roll 0 F = F := by
  funext j
  simp [roll]

theorem roll_period (F : Frame q m) : roll m F = F := by
  funext j
  simp [roll]

private def Alignment (m n : ℕ) : Prop :=
  ∀ j : ZMod m,
    ((j.val : ZMod (2*m)) + n = (j+n).val ∧
      (j.val : ZMod (2*m)) + m + n = (j+n).val + m) ∨
    ((j.val : ZMod (2*m)) + n = (j+n).val + m ∧
      (j.val : ZMod (2*m)) + m + n = (j+n).val)

private theorem aligned {n : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 4) (hn : Step n) :
    Alignment m n := by
  rcases hm with rfl | rfl | rfl <;> rcases hn with rfl | rfl | rfl | rfl <;>
    unfold Alignment <;> decide +kernel

theorem parent_roll {n : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 4) (hn : Step n)
    (F : Frame q (2*m)) : parent (roll n F) = roll n (parent F) := by
  funext j d
  simp only [parent, roll]
  rcases aligned hm hn j with ⟨h, g⟩ | ⟨h, g⟩
  · rw [h, g]
  rw [h, g, add_comm]

variable [NeZero q] {turn : Prop} {F G : Frame q m}

omit [NeZero q] in
theorem stock_roll [NeZero m] (F : Frame q m) (n : ℕ) : stock (roll n F) = stock F := by
  funext d
  exact Equiv.sum_comp (Equiv.addRight (n : ZMod m)) (fun j => F j d)

theorem Fits.roll (h : Fits turn F) (n : ℕ) : Fits turn (Pentagon.roll n F) := by
  refine ⟨fun j => h.size (j+n), ?_⟩
  intro ht j d
  have he := h.half ht (j+n) d
  rw [add_right_comm] at he
  exact he

theorem charge_roll [NeZero m] (F : Frame q m) (n : ℕ) (j : ZMod m) (d : Digit q) :
    charge (roll n F) j d = charge F j d := by
  rw [charge, charge, edge, edge]
  congr 2
  rw [← Equiv.sum_comp (Equiv.addRight (n : ZMod m)) (fun a => ∑ x, F a x * F (a-j) (x-d))]
  simp [roll, sub_add_eq_add_sub]

theorem Matches.roll [NeZero m] (h : Matches turn F G) (a b : ℕ) :
    Matches turn (Pentagon.roll a F) (Pentagon.roll b G) := by
  refine ⟨h.left.roll a, h.right.roll b, ?_⟩
  intro j k d e hd
  simp only [charge_roll]
  exact h.linked j k d e hd

variable {extra : Stock q → Stock q → Prop} {a b : ℕ}

theorem First.roll {F G : Frame q 2} (h : First turn extra F G) (a b : ℕ) :
    First turn extra (Pentagon.roll a F) (Pentagon.roll b G) :=
  ⟨by rw [stock_roll, stock_roll]; exact h.initial, h.matched.roll a b⟩

theorem Second.roll {F G : Frame q 4} (h : Second turn extra F G) (ha : Step a) (hb : Step b) :
    Second turn extra (Pentagon.roll a F) (Pentagon.roll b G) := by
  refine ⟨?_, h.matched.roll a b⟩
  rw [parent_roll (by decide) ha, parent_roll (by decide) hb]
  exact h.first.roll a b

theorem Third.roll {F G : Frame q 8} (h : Third turn extra F G) (ha : Step a) (hb : Step b) :
    Third turn extra (Pentagon.roll a F) (Pentagon.roll b G) := by
  refine ⟨?_, h.matched.roll a b⟩
  rw [parent_roll (by decide) ha, parent_roll (by decide) hb]
  exact h.second.roll ha hb

end ConductorDescent.Pentagon
