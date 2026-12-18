module

public import ConductorDescent.Applications.UnequalVector

/-!
# Reading the two mass equations

The left signs have sum minus one and the right signs
sum one. The last field moves each prescribed sum to
the left of its equation.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

open Triples
open Twin (Signs)
open Progression (Coeffs)

variable {f g : ℕ → ℕ} {p w n j : ℕ} {u v : Coeffs}

private theorem left_coeff (hp : p < w) (hj : j < 19 + n + 1) :
    coeff w p j (mark (DigitCheck.mask (w * (n + 1)) <<< (w * 19))) =
      if j < 19 then 0 else 1 := by
  rw [coeff, at_mark, Nat.testBit_shiftLeft]
  by_cases h : j < 19
  · simp [h, (field_bound hp h).not_ge]
  have hl : w * 19 ≤ j * w + p := by
    have := Nat.mul_le_mul_right w (le_of_not_gt h)
    rw [Nat.mul_comm w 19]
    omega
  have hh := field_bound hp hj
  have ht : j * w + p - w * 19 < w * (n + 1) := by
    rw [Nat.add_assoc, Nat.mul_add] at hh
    omega
  simp [h, hl, mask_bit ht]

private theorem right_coeff (hp : p < w) (hj : j < 19 + n + 1) :
    let b := DigitCheck.mask w <<< (w * (19 + n))
    coeff w p j ⟨DigitCheck.mask (w * 19) ||| b, 0, b⟩ =
      if j < 19 then 1 else if j < 19 + n then 0 else -1 := by
  dsimp only
  rw [coeff, Lanes.atBit, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.zero_testBit]
  by_cases h : j < 19
  · have hi := field_bound hp (show j < 19 + n by omega)
    simp only [h, ite_true, mask_bit (field_bound hp h), hi.not_ge, decide_false, Bool.false_and]
    rfl
  have hl : w * 19 ≤ j * w + p := by
    have := Nat.mul_le_mul_right w (le_of_not_gt h)
    rw [Nat.mul_comm w 19]
    omega
  rw [ite_eq_right h, DigitCheck.mask, Nat.testBit_two_pow_sub_one,
    decide_eq_false (Nat.not_lt.mpr hl), Bool.false_or]
  by_cases hu : j < 19 + n
  · rw [ite_eq_left hu, decide_eq_false (field_bound hp hu).not_ge, Bool.false_and]
    rfl
  have he : j = 19 + n := by omega
  rw [ite_eq_right hu, he, Nat.mul_comm w (19 + n), decide_eq_true (Nat.le_add_right _ _),
    Bool.true_and, Nat.add_sub_cancel_left, mask_bit hp]
  rfl

theorem left_mass (hf : (read f p).card = 19) (hg : (read g p).card = n)
    (hu : Signs (read g p) u) (hv : Signs (read f p) v) (hp : p < w)
    (hm : ∑ i, u i = -1) :
    score w p (19 + n + 1) (mark (DigitCheck.mask (w * (n + 1)) <<< (w * 19)))
      (vector f g p n u v) = 0 := by
  rw [row_value hf hg hu hv _ (fun _ => 0) (fun _ => 1),
    left_coeff hp (Nat.lt_succ_self _)]
  · simp [hm]
  · intro j hj
    rw [left_coeff hp (by omega), ite_eq_left hj]
  intro j hj
  rw [left_coeff hp (by omega), ite_eq_right (by omega)]

theorem right_mass (hf : (read f p).card = 19) (hg : (read g p).card = n)
    (hu : Signs (read g p) u) (hv : Signs (read f p) v) (hp : p < w)
    (hm : ∑ i, v i = 1) :
    let b := DigitCheck.mask w <<< (w * (19 + n))
    score w p (19 + n + 1) ⟨DigitCheck.mask (w * 19) ||| b, 0, b⟩
      (vector f g p n u v) = 0 := by
  dsimp only
  rw [row_value hf hg hu hv _ (fun _ => 1) (fun _ => 0),
    right_coeff hp (Nat.lt_succ_self _)]
  · simp [hm]
  · intro j hj
    rw [right_coeff hp (by omega), ite_eq_left hj]
  intro j hj
  rw [right_coeff hp (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

end ConductorDescent.Unequal
