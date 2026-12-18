module

public import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Applications.TwinPack
public import ConductorDescent.Applications.TwinChoices

/-!
# Coordinates of the compressed row

In the first ten fields a selected column is addressed by
the number of later selections.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

variable {w p o m j n : ℕ} {l : ℕ → ℕ} {f : ℕ → Lanes}

private theorem select_field (hp : p < w) (ho : o < m) (hj : j < 10) (b : ℕ)
    (x y : Lanes) :
    coeff (w * m) (o * w + p) j (select (repeatBits w (m * 10) b) x y) =
      if b.testBit p then coeff (w * m) (o * w + p) j x
      else coeff (w * m) (o * w + p) j y := by
  rw [← grid, ← grid, ← grid, coeff, at_select, repeat_bit hp (field_bound ho hj)]
  rfl

theorem squeeze_coeff (hp : p < w) (ho : o < m)
    (hj : j < 10) (hc : j < Solo.count (maskColumn l p) n) :
    coeff (w * m) (o * w + p) j
      (squeeze (w * m) (fun i => repeatBits w (m * 10) (l i)) f n) =
      coeff w p o (f (Solo.pos (maskColumn l p) (Solo.count (maskColumn l p) n - 1 - j) n)) := by
  induction n generalizing j with
  | zero => simp [Solo.count] at hc
  | succ n ih =>
    rw [squeeze, select_field hp ho hj, Solo.pos, Solo.count]
    rw [Solo.count] at hc
    cases hh : maskColumn l p n
    · simp only [hh, Bool.toNat_false, Nat.add_zero] at hc
      rw [show (l n).testBit p = false from hh]
      simpa only [hh, Bool.false_and, Bool.false_eq_true, ite_false, Bool.toNat_false,
        Nat.add_zero] using ih hj hc
    rw [show (l n).testBit p = true from hh, ite_eq_left rfl]
    simp only [hh, Bool.toNat_true, Nat.add_sub_cancel, Bool.true_and, beq_iff_eq] at hc ⊢
    cases j with
    | zero =>
      rw [first_bit (field_bound hp ho), Nat.sub_zero, ite_eq_left rfl]
      rfl
    | succ j =>
      have hn : Solo.count (maskColumn l p) n ≠ Solo.count (maskColumn l p) n - (j + 1) := by omega
      rw [pushed (field_bound hp ho) (by omega), ite_eq_right hn,
        show Solo.count (maskColumn l p) n - (j + 1) =
          Solo.count (maskColumn l p) n - 1 - j by omega]
      exact ih (by omega) (by omega)

theorem selected (M : ℕ → Bool) (hj : j < Solo.count M n) : M (Solo.pos M j n) = true := by
  induction n with
  | zero => simp [Solo.count] at hj
  | succ n ih =>
    rw [Solo.pos]
    split
    · rename_i he
      rw [Bool.and_eq_true] at he
      exact he.1
    rename_i he
    rw [Solo.count] at hj
    apply ih
    cases h : M n <;> simp [h] at he hj <;> omega

end ConductorDescent.Twin
