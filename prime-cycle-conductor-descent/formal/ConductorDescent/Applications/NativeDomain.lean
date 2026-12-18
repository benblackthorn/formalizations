module

public import ConductorDescent.Applications.NativeOrientation
public import ConductorDescent.Applications.NativeWalks

/-!
# Soundness of the common row conditions

The same column checks serve every window. They establish
valid digits, the five class sizes, the centre of the zero
class and the correct orientation.
-/

public section

namespace ConductorDescent.Nineteen.Columns

open OddCatalog SignedKeys

/-- Tests not depending on the particular window. -/
@[expose]
def domain (b : Bank) :=
  flip (gt (color b 0) (reflected b) 19) &&& flip (bad b) &&&
  sizeMask b 0 &&& sizeMask b 1 &&& sizeMask b 2 &&& sizeMask b 3 &&& sizeMask b 4 &&&
  sumMask (color b 0) 0

variable {b : Bank} {i : ℕ}

private theorem shape (h : Valid b i)
    (h₀ : (sizeMask b 0).testBit i = true) (h₁ : (sizeMask b 1).testBit i = true)
    (h₂ : (sizeMask b 2).testBit i = true) (h₃ : (sizeMask b 3).testBit i = true)
    (h₄ : (sizeMask b 4).testBit i = true) : Flat (row b i) := by
  intro d
  have he : ∀ a : ZMod 5, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by decide
  have e₀ := size_ok h (by decide : 0 < 5) h₀
  have e₁ := size_ok h (by decide : 1 < 5) h₁
  have e₂ := size_ok h (by decide : 2 < 5) h₂
  have e₃ := size_ok h (by decide : 3 < 5) h₃
  have e₄ := size_ok h (by decide : 4 < 5) h₄
  rw [Nat.cast_zero] at e₀
  rw [Nat.cast_one] at e₁
  rw [Nat.cast_ofNat] at e₂ e₃ e₄
  rcases he d with rfl | rfl | rfl | rfl | rfl
  · rw [e₀]
    decide
  · rw [e₁]
    decide
  · rw [e₂]
    decide
  · rw [e₃]
    decide
  rw [e₄]
  decide

theorem in_domain (hi : i < width) (hd : (domain b).testBit i = true) :
    Valid b i ∧ Flat (row b i) ∧ centre (row b i) 0 = 0 ∧
      zeroCode (row b i) ≤ zeroCode (reverse (row b i)) := by
  simp only [domain, Nat.testBit_and, Bool.and_eq_true, flip_bit hi,
    Bool.not_eq_true'] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨hr, hb⟩, h₀⟩, h₁⟩, h₂⟩, h₃⟩, h₄⟩, hc⟩ := hd
  have h : Valid b i := ⟨hi, hb⟩
  refine ⟨h, shape h h₀ h₁ h₂ h₃ h₄, ?_, ?_⟩
  · simpa only [Nat.cast_zero] using centre_eq h (by decide : 0 < 5) (by decide : 0 < 19) hc
  rw [← direct_code h, ← reflected_code h]
  exact Nat.le_of_not_gt fun hn =>
    Bool.false_ne_true (hr.symm.trans ((polarity hi).mpr hn))

end ConductorDescent.Nineteen.Columns
