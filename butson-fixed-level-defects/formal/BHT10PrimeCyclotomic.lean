module

public import BHT10PrimeMark
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Data.Nat.Totient

public section

/- Rational coefficients at the printed positive character.  Subtract
   the top coefficient before applying the minimal polynomial bound. -/
noncomputable section

namespace BHT10.Rational

open Polynomial Fourier
open BHPrintedPair.P8 (positive)

variable {p : ℕ} [Fact p.Prime]

/-- Sum rational coefficients against the positive prime-order character. -/
@[expose] def sumMark (c : ZMod p → ℚ) : ℂ :=
  ∑ x : ZMod p, mark x * algebraMap ℚ ℂ (c x)

/-- Form a rational polynomial using least nonnegative representatives as exponents. -/
def pack (c : ZMod p → ℚ) : Polynomial ℚ :=
  ∑ x : ZMod p, C (c x) * X ^ x.val

/-- Linear functional extracting the coefficient at a chosen natural index. -/
def atIndex (n : ℕ) : Polynomial ℚ →+ ℚ where
  toFun f := f.coeff n
  map_zero' := coeff_zero n
  map_add' f g := coeff_add f g n

theorem read_index (c : ZMod p → ℚ) (n : ℕ) :
    (pack c).coeff n = ∑ x : ZMod p, if n = x.val then c x else 0 := by
  change atIndex n (pack c) = _
  rw [pack, map_sum]
  exact Finset.sum_congr rfl fun x _ => coeff_C_mul_X_pow (c x) x.val n

theorem read_pack (c : ZMod p → ℚ) (y : ZMod p) :
    (pack c).coeff y.val = c y := by
  rw [read_index, Finset.sum_eq_single y]
  · rw [ite_eq_left rfl]
  · intro x _ h
    apply ite_eq_right
    intro e
    apply h
    calc
      x = (x.val : ZMod p) := (ZMod.natCast_zmod_val x).symm
      _ = y := by rw [← e, ZMod.natCast_zmod_val]
  · simp

/-- Last residue representative, corresponding to the degree of the prime cyclotomic polynomial. -/
def top (p : ℕ) : ZMod p := ((p-1 : ℕ) : ZMod p)

theorem lower_pack (c : ZMod p → ℚ) (ht : c (top p) = 0) :
    (pack c).natDegree ≤ p-2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [read_index]
  apply Finset.sum_eq_zero
  intro x _
  split
  · rename_i e
    have h : x.val = p-1 := by
      have hlt := x.val_lt
      omega
    have eq : x = top p := by
      rw [top, ← h, ZMod.natCast_zmod_val]
    exact (congrArg c eq).trans ht
  · rfl

theorem read_eval (c : ZMod p → ℚ) : aeval (positive p) (pack c) = sumMark c := by
  rw [pack, map_sum]
  unfold sumMark
  apply Finset.sum_congr rfl
  intro x _
  rw [map_mul, aeval_C, map_pow, aeval_X, mark, mul_comm]

theorem flat (c : ZMod p → ℚ) (h : sumMark c = 0) (x y : ZMod p) : c x = c y := by
  let d := fun j => c j - c (top p)
  have e : (∑ j : ZMod p, mark j) = 0 := by
    simpa only [mul_one, ite_eq_right one_ne_zero] using (ortho (1 : ZMod p))
  have hz : aeval (positive p) (pack d) = 0 := by
    rw [read_eval]
    simp only [sumMark, d, map_sub, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, e, zero_mul, sub_zero]
    exact h
  have hd : pack d = 0 := by
    by_contra ne
    have hx := natDegree_le_of_dvd (minpoly.dvd ℚ (positive p) hz) ne
    have hp := (Fact.out : p.Prime)
    rw [← cyclotomic_eq_minpoly_rat (primitive p) hp.pos,
      natDegree_cyclotomic, Nat.totient_prime hp] at hx
    have he := lower_pack d (sub_self _)
    have ht := hp.two_le
    omega
  have z (j : ZMod p) : c j = c (top p) := by
    apply sub_eq_zero.mp
    change d j = 0
    rw [← read_pack d j, hd, coeff_zero]
  exact (z x).trans (z y).symm

end BHT10.Rational
