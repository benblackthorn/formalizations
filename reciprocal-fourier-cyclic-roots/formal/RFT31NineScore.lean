module

public import RFT31NineOrbitDefinitions
import Mathlib.Algebra.Group.Units.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

/-- First comparison wins even if both vanish. -/
abbrev digit (a b : Phase) : ℕ :=
  if b = 3 * a then 1 else if b = 4 * a then 2 else 0

/-- Three base-five digits comparing nearby letters to the first shifted letter. -/
abbrev code (w : Word) (j h : Time) : ℕ :=
  let a := w (j + h)
  25 * digit a (w (j + 3 * h)) + 5 * digit a (w (j + 7 * h)) + digit a (w (j - h))

/-- Sum of squared codes in opposite directions at a zero letter, zero elsewhere. -/
abbrev localScore (w : Word) (k j : Time) : ℕ :=
  if w j = 0 then code w j k ^ 2 + code w j (-k) ^ 2 else 0

/-- Sum of the local scores over the word. -/
noncomputable abbrev score (w : Word) (k : Time) : ℕ := ∑ j, localScore w k j

/-- Product of the two word scores for one direction. -/
noncomputable abbrev product (x : Pair) (k : Time) : ℕ := score (x false) k * score (x true) k

theorem digit_unit {s : Phase} (hs : IsUnit s) (a b : Phase) :
    digit (s * a) (s * b) = digit a b := by
  have e (n : Phase) : s * b = n * (s * a) ↔ b = n * a := by
    rw [mul_left_comm n s, hs.mul_right_inj]
  simp only [digit, e]

theorem code_shift (w : Word) (t r : Time) {s : Phase} (hs : IsUnit s) (j k : Time) :
    code (fun i => s * w (t * i + r)) j k = code w (t * j + r) (t * k) := by
  have h (c : Time) : t * (j + c * k) + r = t * j + r + c * (t * k) := by
    rw [mul_add, mul_left_comm t c, add_right_comm]
  have h₁ : t * (j + k) + r = t * j + r + t * k := by rw [mul_add, add_right_comm]
  have h₂ : t * (j - k) + r = t * j + r - t * k := by
    rw [mul_sub, sub_eq_add_neg, sub_eq_add_neg, add_right_comm]
  simp only [code, h, h₁, h₂, digit_unit hs]

theorem line_shift (w : Word) (t r : Time) {s : Phase} (hs : IsUnit s) (k j : Time) :
    localScore (fun i => s * w (t * i + r)) k j = localScore w (t * k) (t * j + r) := by
  have e : s * w (t * j + r) = 0 ↔ w (t * j + r) = 0 := by
    simpa only [mul_zero] using (hs.mul_right_inj (b := w (t * j + r)) (c := 0))
  simp only [localScore, e, code_shift w t r hs, mul_neg]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
