module

public import ConductorDescent.NineMotion.Middle.Reading
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Tactic.Ring

/-!
# Signed comparisons

Offset each signed integer by half a field. Its top bit then
records the sign. Applying this mask to the same word gives
the positive part, hence the absolute value.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Lanes

variable {n w i : ℕ} {f : ℕ → ℤ} {p : ℕ → Bool}

/-- Each entry fits in the signed range of a w-bit field. -/
@[expose] def room (n w : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ i < n, -(2 : ℤ)^(w-1) ≤ f i ∧ f i < (2 : ℤ)^(w-1)

/-- Bias each field by 2^(w − 1) to encode its signed value as an unsigned integer. -/
@[expose] def offset (n w : ℕ) (x : ℤ) := ((2:ℤ)^(w-1)*stripe n w+x).toNat

/-- Put a low bit in each field whose signed entry is nonnegative. -/
@[expose] def signs (n w : ℕ) (x : ℤ) : ℕ :=
  (offset n w x >>> (w-1)) &&& stripe n w

/-- Retain the signed entries of x selected by y and zero the remaining fields. -/
@[expose] def gated (n w y : ℕ) (x : ℤ) : ℤ :=
  (mask w y (offset n w x) : ℤ) - (2:ℤ)^(w-1)*y

/-- Compute absolute values as twice the nonnegative part minus the original entry. -/
@[expose] def magnitude (n w : ℕ) (x : ℤ) : ℤ := 2*gated n w (signs n w x) x - x

private theorem raised (hw : 0 < w) (hf : room n w f) :
    fits n w (fun i => (2:ℤ)^(w-1) + f i) := by
  intro i hi
  have h := hf i hi
  have he : (2 : ℤ)^w = 2^(w-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel hw]
  dsimp only
  omega

private theorem raised_word (hw : 0 < w) (f : ℕ → ℤ) :
    offset n w (word n w f) = (word n w (fun i => (2:ℤ)^(w-1) + f i)).toNat := by
  rw [offset,stripe_word _ hw,times,plus]
  simp

private theorem top {x : ℤ} {k : ℕ} (h : -(2:ℤ)^k ≤ x ∧ x < (2:ℤ)^k) :
    ((2:ℤ)^k+x).toNat.testBit k = decide (0 ≤ x) := by
  have he : ((2:ℤ)^k+x).toNat = 2^k+x.toNat - (-x).toNat := by
    rw [show (2:ℤ)^k = ↑((2:ℕ)^k) by simp]
    omega
  have hr : (2:ℤ)^k = ↑((2:ℕ)^k) := by simp
  rw [he]
  by_cases hx : 0 ≤ x
  · have ht : x.toNat < 2^k := by omega
    rw [show (-x).toNat = 0 by omega, Nat.sub_zero, Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow ht, decide_eq_true hx]
    rfl
  rw [decide_eq_false hx]
  apply Nat.testBit_lt_two_pow
  have ht := Nat.two_pow_pos k
  omega

theorem sign_bit (hw : 0 < w) (hf : room n w f) (hi : i < n) :
    (offset n w (word n w f) >>> (w-1)).testBit (i*w) = decide (0 ≤ f i) := by
  rw [raised_word hw, Nat.testBit_shiftRight, Nat.add_comm (w-1),
    bit (raised hw hf) hi (show w-1 < w by omega)]
  exact top (hf i hi)

theorem sign_word (hw : 0 < w) (hf : room n w f) :
    (signs n w (word n w f) : ℤ) = word n w (flag (fun i => decide (0 ≤ f i))) :=
  select_flag hw _ fun _ hi => sign_bit hw hf hi

theorem gated_word (hw : 0 < w) (hf : room n w f)
    {y : ℕ} (hy : (y : ℤ) = word n w (flag p)) :
    gated n w y (word n w f) = word n w (fun i => if p i then f i else 0) := by
  rw [gated,raised_word hw,select hw _ hy (raised hw hf),hy,times,minus]
  apply word_congr
  intro i _
  simp only [flag]
  split <;> simp

theorem magnitude_word (hw : 0 < w) (hf : room n w f) :
    magnitude n w (word n w f) = word n w (fun i => |f i|) := by
  rw [magnitude,gated_word hw hf (sign_word hw hf),times,minus]
  apply word_congr
  intro i _
  simp only [decide_eq_true_eq]
  split
  · rw [abs_of_nonneg ‹_›]
    ring
  rw [abs_of_nonpos (le_of_not_ge ‹_›)]
  ring

end ConductorDescent.NineMotion.Middle.Lanes
