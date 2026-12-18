module

public import ConductorDescent.Applications.DigitDescend
public import ConductorDescent.Applications.DigitOffered

/-!
# Complementary codes and their intervals

Number each mask's eight codes consecutively. The two
extreme codes and the two central codes occur in pairs.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Collapse at a code and at its complementary code. -/
@[expose]
def Both (n c : ℕ) : Prop := Collapse n c ∧ Collapse n (7 - c)

variable {n c d id : ℕ}

theorem both_of_supplied (hn : n < 327) (hs : supplies (paired n c) d id = true)
    (he : NoPoint 2 d (offered id 2 d)) : Both n c := by
  constructor
  · exact collapse_of_supplied (B := paired n c) (p := 0) (by simp [paired]) hn hs
      (he 0 (by decide))
  exact collapse_of_supplied (B := paired n c) (p := 1) (by simp [paired]) hn hs
      (he 1 (by decide))

theorem both_of_verified (hn : n < 327) (h : verify (paired n c) 6 6 11 2 = true) :
    Both n c := by
  constructor
  · exact collapse_of_verified (B := paired n c) (p := 0) (by simp [paired]) hn (by decide) h
  exact collapse_of_verified (B := paired n c) (p := 1) (by simp [paired]) hn (by decide) h

private theorem on_mask (h : ∀ j < 8, Collapse n j) : Solved (n * 8) 8 := by
  intro i hi hu
  rw [show i / 8 = n by omega]
  exact h _ (by omega)

theorem Both.interval (h : Both n 0) (hm : Solved (n * 8 + 1) 6) : Solved (n * 8) 8 := by
  apply on_mask
  intro j hj
  by_cases he : j = 0
  · exact he.symm ▸ h.1
  by_cases he' : j = 7
  · exact he'.symm ▸ h.2
  exact hm.system hj (by omega) (by omega)

theorem Both.inner (h : Both n 3) : Solved (n * 8 + 3) 2 := by
  intro i hi hu
  rw [show i / 8 = n by omega]
  rcases show i % 8 = 3 ∨ i % 8 = 4 by omega with he | he
  · rw [he]
    exact h.1
  rw [he]
  exact h.2

end ConductorDescent.DigitCheck
