module

public import ConductorDescent.Applications.DigitTimes

/-!
# The two known factors in the projected equations

Read the second height word with its sign. Reverse the first
word exactly when required by the orientation bit. The time
projector is common to all systems at each projection.
-/

public section

namespace ConductorDescent.DigitCheck

open Motion

/-- Repeat the same scalar at every position. -/
@[expose]
def uniform (w : ℕ) (z : ZMod 5) : Lanes :=
  ⟨if z = 0 then 0 else mask w,
    if z.val = 2 ∨ z.val = 3 then mask w else 0, if 2 < z.val then mask w else 0⟩

/-- A coefficient of the time projector. -/
@[expose]
def kernel (w : ℕ) (a : Bool) (j : ℕ) : Lanes :=
  OddCatalog.small (fun i => uniform w (projector a (time i))) j

/-- Signed membership, converted into the coefficient field. -/
@[expose]
def entry (B : Batch) (b : Bool) (j : ℕ) : Lanes :=
  retain (moving B b j) ⟨mask B.width, 0, negative B b⟩

/-- The known word to be convolved with the projector. -/
@[expose]
def operand (B : Batch) (a b : Bool) (j : ℕ) : Lanes :=
  if b then entry B true j
  else select (reversed B a) (entry B false ((29 - j) % 29)) (entry B false j)

/-- The factor as a physical word in one system. -/
@[expose]
def known (n c : ℕ) (a b : Bool) : ResidueWord :=
  if b then reduction (height n c true)
  else orient (direction c a) (reduction (height n c false))

variable {B : Batch} {p w j : ℕ}

theorem at_uniform (hp : p < w) (z : ZMod 5) : (uniform w z).atBit p = z := by
  have hx (h : Prop) [Decidable h] :
      (if h then mask w else 0).testBit p = decide h := by
    split <;> simp_all [mask_bit hp]
  have hy : (if z = 0 then 0 else mask w).testBit p = decide (z ≠ 0) := by
    split <;> simp_all [mask_bit hp]
  simp only [uniform, Lanes.atBit, hx, hy]
  exact (by decide : ∀ u : ZMod 5,
    value (decide (u ≠ 0)) (decide (u.val = 2 ∨ u.val = 3)) (decide (2 < u.val)) = u) z

theorem at_entry (hp : p < B.width) (hj : j < 29) (b : Bool) :
    (entry B b j).atBit p = reduction (height (B.row p) (B.code p) b) (time j) := by
  rw [entry, at_retain, reduction, height_at hp hj]
  simp only [Lanes.atBit, mask_bit hp, Nat.zero_testBit]
  cases (moving B b j).testBit p <;> cases (negative B b).testBit p <;> decide

theorem at_operand (hp : p < B.width) (hj : j < 29) (a b : Bool) :
    (operand B a b j).atBit p = known (B.row p) (B.code p) a b (time j) := by
  cases b
  · simp only [operand, Bool.false_eq_true, ite_false, at_select, reversed, bits_at hp,
      at_entry hp hj, at_entry hp (Nat.mod_lt _ (by decide)), time_neg hj, known, orient]
    split <;> rfl
  exact at_entry hp hj true

end ConductorDescent.DigitCheck
