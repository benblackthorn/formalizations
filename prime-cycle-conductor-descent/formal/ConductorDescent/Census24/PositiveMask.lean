module

public import ConductorDescent.Applications.ArcFrame

/-!
# The 462 unlabelled splits of a twelve-element column

An exchange of children puts slot zero in the second child.
Use the ordinary order on the remaining twelve-bit masks.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

/-- All choices of six slots with slot zero omitted. -/
@[expose]
def choices := (List.range 4096).filter fun m =>
  !m.testBit 0 && ((List.range 12).countP m.testBit == 6)

/-- The list used in the quarter calculations. -/
@[expose]
noncomputable def masks : List ℕ := eval% (delta% choices)

/-- Slot `s` goes to the first child under choice `a`. -/
@[expose]
noncomputable def pick (a s : ℕ) : Bool := (masks.getD a 0).testBit s

/-- For `a < 462` and `b < 463`, an index congruent to each modulo its period. -/
@[expose]
def address (a b : ℕ) := a + 462*((a+463-b)%463)

theorem masks_length : masks.length = 462 := by decide +kernel

theorem address_left (a b : ℕ) (ha : a < 462) : address a b % 462 = a := by
  simp [address, Nat.mod_eq_of_lt ha]

theorem address_right (a b : ℕ) (hb : b < 463) : address a b % 463 = b := by
  unfold address
  omega

theorem address_lt {a b : ℕ} (ha : a < 462) : address a b < 213906 := by
  unfold address
  omega

theorem masks_eq : masks = choices := by decide +kernel

end ConductorDescent.Pentagon.Positive
