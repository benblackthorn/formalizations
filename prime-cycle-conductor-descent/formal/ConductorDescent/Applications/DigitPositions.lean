module

public import ConductorDescent.Applications.DigitAddresses

/-!
# The masks and a movable pivot at each address

Read both physical rows directly from the low 58 bits and
compare to the addressed masks one site at a time. Pick the
least marked site of the first row as the pivot.
-/

public section

namespace ConductorDescent.DigitCheck

open OddCatalog

/-- Membership in the first proposed mask. -/
@[expose]
def xBit (n j : ℕ) : Bool := (record n).testBit j

/-- Membership in the second proposed mask. -/
@[expose]
def yBit (n j : ℕ) : Bool := (record n).testBit (29 + j)

/-- Find the first set bit among the indicated final sites, with default zero. -/
@[expose]
def firstBit (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if xBit n (28 - j) then 28 - j else firstBit n j

/-- A site at which to fix the first phase. -/
@[expose]
def anchor (n : ℕ) : ℕ := firstBit n 29

private theorem check : ∀ n : Fin 327, (anchor n < 29 ∧ xBit n (anchor n) = true) ∧
    0 < factor n ∧
    ∀ j : Fin 29, xBit n j = (entry j).testBit (index n) ∧
      yBit n j = (entry ((factor n * j.val) % 29)).testBit (index n + gap n) := by decide +kernel

variable {n j : ℕ}

theorem first_bit (hn : n < 327) (hj : j < 29) :
    (j : ZMod 29) ∈ first (address n) ↔ xBit n j = true := by
  rw [first, at_site, ZMod.val_natCast_of_lt hj]
  exact (congrArg (· = true) (check ⟨n, hn⟩ |>.2.2 ⟨j, hj⟩).1.symm).to_iff

theorem second_bit (hn : n < 327) (hj : j < 29) :
    (j : ZMod 29) ∈ second (address n) ↔ yBit n j = true := by
  have he := (check ⟨n, hn⟩ |>.2.2 ⟨j, hj⟩).2
  simp only [second, address, pull_mem, add_zero, at_site, Nat.sub_add_cancel (check ⟨n, hn⟩).2.1,
    ← Nat.cast_mul, ZMod.val_natCast]
  rw [he]

theorem anchor_site (hn : n < 327) :
    anchor n < 29 ∧ (anchor n : ZMod 29) ∈ first (address n) := by
  have h := (check ⟨n, hn⟩).1
  exact ⟨h.1, (first_bit hn h.1).mpr h.2⟩

end ConductorDescent.DigitCheck
