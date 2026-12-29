module

public import RFT31OriginalTernaryData
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace RFT31.OriginalTernaryPremises

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed
  (candidates ternaryClause)

/-- The residue of the exponent on the numerator minus the denominator. -/
@[expose] def difference (a b : Fin 3) : Fin 3 :=
  ⟨(a.val + 3 - b.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Integer coefficient pairs for 1, X, and X² modulo X²+X+1. -/
@[expose] def coeff (a : Fin 3) : ℤ × ℤ :=
  match a.val with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | _ => (-1, -1)

/-- Two coefficients of the sole physical shore's positive-lag sum. -/
@[expose] def tally {n : ℕ} [NeZero n] (w : ZMod n → Fin 3) (h : ZMod n) : ℤ × ℤ :=
  ((∑ j, (coeff (difference (w (j + h)) (w j))).1),
   (∑ j, (coeff (difference (w (j + h)) (w j))).2))

/-- Executable comparison at one lag, not a whole-list decision procedure. -/
@[expose] def checkLag (r : Row) (h : ZMod r.n) : Bool :=
  letI : NeZero r.n := ⟨r.nonzero⟩
  let a := tally (word r false) h
  let b := tally (word r true) h
  decide (a.1 + b.1 + 2 = 0 ∧ a.2 + b.2 = 0)

/-- The exact finite premises from the input row; no class claim. -/
@[expose] def Checks (r : Row) : Prop :=
  ∀ h : ZMod r.n, h ≠ 0 → checkLag r h = true

private theorem reduce_pow (ξ : ℂ) (hc : ξ ^ 3 = 1) (k : ℕ) :
    ξ ^ (k % 3) = ξ ^ k := by
  calc
    ξ ^ (k % 3) = ξ ^ (k % 3) * (ξ ^ 3) ^ (k / 3) := by simp [hc]
    _ = ξ ^ (k % 3 + 3 * (k / 3)) := by simp only [pow_add, pow_mul]
    _ = ξ ^ k := by rw [Nat.mod_add_div]

private theorem ratio (ξ : ℂ) (hc : ξ ^ 3 = 1) (hn : ξ ≠ 0) (a b : Fin 3) :
    ξ ^ a.val / ξ ^ b.val = ξ ^ (difference a b).val := by
  apply (div_eq_iff (pow_ne_zero _ hn)).2
  have hb : b.val ≤ a.val + 3 :=
    le_trans (Nat.le_of_lt b.isLt) (Nat.le_add_left 3 a.val)
  change ξ ^ a.val = ξ ^ ((a.val + 3 - b.val) % 3) * ξ ^ b.val
  rw [reduce_pow ξ hc, ← pow_add, Nat.sub_add_cancel hb, pow_add, hc, mul_one]

private theorem eval_coeff (ξ : ℂ) (hp : ξ ^ 2 + ξ + 1 = 0) (a : Fin 3) :
    ξ ^ a.val = ((coeff a).1 : ℂ) + ((coeff a).2 : ℂ) * ξ := by
  fin_cases a <;> norm_num [coeff]; linear_combination hp

private theorem read_lag {n : ℕ} [NeZero n] (ξ : ℂ) (hc : ξ ^ 3 = 1)
    (hn : ξ ≠ 0) (hp : ξ ^ 2 + ξ + 1 = 0) (w : ZMod n → Fin 3) (h : ZMod n) :
    (∑ j, ξ ^ (w (j + h)).val / ξ ^ (w j).val) =
      ((tally w h).1 : ℂ) + ((tally w h).2 : ℂ) * ξ := by
  simp only [tally, Int.cast_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    (ratio ξ hc hn (w (j + h)) (w j)).trans (eval_coeff ξ hp _)

private theorem nonzero_cube {ξ : ℂ} (hc : ξ ^ 3 = 1) : ξ ≠ 0 := by
  intro h
  rw [h] at hc
  norm_num at hc

private theorem cyclo_three (ξ : ℂ) (hc : ξ ^ 3 = 1) (hu : ξ ≠ 1) :
    ξ ^ 2 + ξ + 1 = 0 := by
  have hh : (ξ - 1) * (ξ ^ 2 + ξ + 1) = 0 := by
    calc
      _ = ξ ^ 3 - 1 := by ring
      _ = 0 := by rw [hc, sub_self]
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hu)

/-- A fixed datum needs no assumed dephasing of either shore. -/
theorem cube_read (r : Row) (ξ : ℂ) (hc : ξ ^ 3 = 1)
    (side : Bool) (j : ZMod r.n) : decoded r ξ side j ^ 3 = 1 := by
  unfold decoded
  calc
    (ξ ^ (word r side j).val) ^ 3 = (ξ ^ 3) ^ (word r side j).val := by
      simp only [← pow_mul]
      rw [Nat.mul_comm]
    _ = 1 := by simp [hc]

/-- The finite Boolean check entails the actual joint lag over the complex field. -/
theorem joint_lag (r : Row) (ξ : ℂ) (hc : ξ ^ 3 = 1) (hu : ξ ≠ 1)
    (ok : Checks r) (h : ZMod r.n) (hh : h ≠ 0) :
    let : NeZero r.n := ⟨r.nonzero⟩
    (∑ j, decoded r ξ false (j + h) / decoded r ξ false j) +
      (∑ j, decoded r ξ true (j + h) / decoded r ξ true j) = -2 := by
  intro inst
  let a := tally (word r false) h
  let b := tally (word r true) h
  have pass : a.1 + b.1 + 2 = 0 ∧ a.2 + b.2 = 0 :=
    of_decide_eq_true (ok h hh)
  have c0 : (a.1 : ℂ) + (b.1 : ℂ) + 2 = 0 := by
    simpa using congrArg (fun z : ℤ => (z : ℂ)) pass.1
  have c1 : (a.2 : ℂ) + (b.2 : ℂ) = 0 := by
    simpa using congrArg (fun z : ℤ => (z : ℂ)) pass.2
  unfold decoded
  rw [read_lag ξ hc (nonzero_cube hc) (cyclo_three ξ hc hu) (word r false) h,
    read_lag ξ hc (nonzero_cube hc) (cyclo_three ξ hc hu) (word r true) h]
  change ((a.1 : ℂ) + ((a.2 : ℂ) * ξ)) +
    ((b.1 : ℂ) + ((b.2 : ℂ) * ξ)) = -2
  linear_combination c0 + ξ * c1

/-- Apply the existing unrestricted-conductor conclusion at the literal labels. -/
theorem all_labelled_shores (R : Roster) (ξ : ℂ) (hc : ξ ^ 3 = 1) (hu : ξ ≠ 1)
    (ok : ∀ i, Checks (R i)) (T : ternaryClause) :
    ∀ (i : Fin 155) (side : Bool),
      let : NeZero (R i).n := ⟨(R i).nonzero⟩
      (candidates (decoded (R i) ξ side)).Finite := by
  intro i side
  let r := R i
  let : NeZero r.n := ⟨r.nonzero⟩
  have q := T r.n r.upto (decoded r ξ false) (decoded r ξ true)
    (cube_read r ξ hc false) (cube_read r ξ hc true)
    (joint_lag r ξ hc hu (ok i))
  cases side with
  | false => exact q.1
  | true => exact q.2

end RFT31.OriginalTernaryPremises
