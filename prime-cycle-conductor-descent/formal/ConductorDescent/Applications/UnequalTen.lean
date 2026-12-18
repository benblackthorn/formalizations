module

public import ConductorDescent.Applications.UnequalTest

/-!
# Testing every restoration for ten sites at two

The six possible sizes of the negative support determine
four nonempty intervals. Each interval includes all ways
to restore the common sites.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

/-- Addresses with the indicated sizes of the two supports. -/
@[expose]
def addresses (p q : ℕ) :=
  OddCatalog.walk 30 up (fun _ => 1) 29 p &&& OddCatalog.walk 30 down (fun _ => 1) 29 q

/-- A verified interval with all restorations ruled out. -/
@[expose]
def Closed (p q : ℕ) : Prop :=
  addresses p q = 0 ∨ ∃ a w d : ℕ, addresses p q = DigitCheck.mask w <<< a ∧
    w ≤ OddCatalog.width ∧ trial a w (24 - p - q) (5 - q) (19 - p + q) d = true

theorem ten (q : ℕ) (hq : q ≤ 5) : Closed (q + 5) q := by
  have he : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr ⟨23044, 2, 6, by decide +kernel, by decide, by decide +kernel⟩
  · exact .inr ⟨23046, 13, 6, by decide +kernel, by decide, by decide +kernel⟩
  · exact .inr ⟨23059, 49, 6, by decide +kernel, by decide, by decide +kernel⟩
  exact .inr ⟨28986, 117, 6, by decide +kernel, by decide, by decide +kernel⟩

end ConductorDescent.Unequal
