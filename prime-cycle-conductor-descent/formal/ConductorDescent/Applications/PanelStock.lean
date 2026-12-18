module

public import ConductorDescent.Applications.ArcTransport
import ConductorDescent.Applications.ArcStock

/-!
# Reading the four nonzero inventory classes

One digit count per class suffices because the completed
inventory is constant on that class. Read the zero class
with the missing mark included.
-/

public section

namespace ConductorDescent.Pentagon.Panels

open Grid Binary


/-- Completed count at one of the five first digits. -/
@[expose]
def supply (x i : ℕ) := cell x i + cell x (25+i) + if i = 0 then 1 else 0

/-- The total on the two opposite classes, read at their first digits. -/
@[expose]
def both (x d : ℕ) := supply x d + supply x (5-d)

variable {x y : ℕ}

theorem quantity (x : ℕ) (d : Digit 5) :
    supply x d.val = stock (Parity.read x) d + mark d := by
  simp only [supply, Parity.stock_two, Parity.read, Parity.read,
    show (0 : ZMod 2).val = 0 by decide, show (1 : ZMod 2).val = 1 by decide,
    Nat.zero_mul, Nat.one_mul, Nat.zero_add]
  simp [mark]

theorem first_digit (h : Parity.Good (Parity.read x)) (d : Digit 5) :
    supply x (d.val%5) = stock (Parity.read x) d + mark d := by
  apply Eq.trans _ (h.2 (↑(d.val%5)) d
    ((by decide +kernel : ∀ j : Digit 5, 5*↑(j.val%5) = 5*j) d))
  have hh := quantity x (↑(d.val%5))
  have hl : d.val%5 < 25 := (Nat.mod_lt _ (by decide : 0 < 5)).trans (by decide)
  rwa [ZMod.val_natCast_of_lt hl] at hh

private theorem pair_eq (h : Parity.Good (Parity.read x)) (d : Digit 5)
    (hd : d = 1 ∨ d = 2) :
    both x d.val = stock (Parity.read x) d + stock (Parity.read x) (-d) := by
  have hf := first_digit h (-d)
  have he := quantity x d
  have hm : mark d = 0 ∧ mark (-d) = 0 ∧ (-d).val%5 = 5-d.val := by
    rcases hd with rfl | rfl <;> decide
  rw [hm.2.2, hm.2.1, Nat.add_zero] at hf
  rw [both, he, hm.1, Nat.add_zero, hf]

theorem full_pair (h : Parity.Eligible x y) (d : Digit 5) (hd : d = 1 ∨ d = 2) :
    both x d.val + both y d.val ≠ 1 := by
  have he := h.extra.1 d (by rcases hd with rfl | rfl <;> decide)
  rw [pair_eq h.left d hd, pair_eq h.right d hd, add_add_add_comm]
  exact he

end ConductorDescent.Pentagon.Panels
