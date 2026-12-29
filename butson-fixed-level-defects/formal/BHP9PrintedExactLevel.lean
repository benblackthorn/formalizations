module

import BHC5TowerLevel

public import BHP9PrintedStatement
public import BHP3DisplayStatement

import BHP9PrintedResidual
import BHP9PrintedWords
import BHP9FreshGram
import BHC5PrimitiveRectangle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

public section

noncomputable section
namespace BHP9.Printed.ExactLevel

open scoped ComplexConjugate
open BHT1TensorStatement (power)
open Butson.SheetMeasure.Physical (Balanced Gram balanced_tensor forced_order)

private theorem clock_root (q : ℕ) [NeZero q] : IsPrimitiveRoot (positive q) q :=
  Complex.isPrimitiveRoot_exp q (NeZero.ne q)

open Butson.SheetMeasure.Physical (exponent)

private theorem power_upper {q : ℕ} [NeZero q] (hq : 12 ∣ q) (r : ℕ)
    (x y : Fin r → Site × ZMod q) : power (K q) r x y ^ q = 1 := by
  have hseed : root ^ q = 1 := (primitive.pow_eq_one_iff_dvd q).mpr hq
  change (∏ s : Fin r, K q (x s) (y s)) ^ q = 1
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one (fun s _ => ?_)
  change (root ^ digit (x s).1 (y s).1 * positive q ^ ((x s).2 * (y s).2).val) ^ q = 1
  rw [mul_pow, exponent root hseed, exponent (positive q) (clock_root q).pow_eq_one, one_mul]

private theorem link_gram {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (e : Link A B) (hb : Balanced B) :
    (∀ i j, A i j * conj (A i j) = 1) ∧ Gram (fun i j => A i j) := by
  constructor
  · intro i j
    have z := e.quotient i i j
    rw [e.left, hb.flat, one_mul] at z
    exact z
  · intro i k
    have z := e.weighted i k (fun _ => (1 : ℂ))
    simp only [mul_one] at z
    rw [z, hb.rows]
    by_cases h : i = k
    · subst k
      simp only [ite_true, e.left, one_mul]
    · have he : e.R i ≠ e.R k := e.R.injective.ne h
      simp only [ite_eq_right he, ite_eq_right h, mul_zero]

private theorem word_BH {q : ℕ} [NeZero q] (hq : 12 ∣ q) (r : ℕ) :
    BHP3Printed.BH (power (K q) r) q := by
  have gram := link_gram ((original.withClock q (positive q)).words r)
    (balanced_tensor (Clock.inflated_gram (clock_root q) Fresh.balanced) r)
  exact ⟨gram.1, gram.2, power_upper hq r⟩

/-- Constant zero word used as the origin of the exact-level rectangle. -/
private def flatWord (q r : ℕ) : Fin r → Site × ZMod q :=
  Function.const (Fin r) (0, 0)

/-- Word with a single unit pulse in the Fourier coordinate at the specified position. -/
private def pulseWord (q : ℕ) {r : ℕ} (k : Fin r) : Fin r → Site × ZMod q :=
  fun t => (0, if t = k then 1 else 0)

private theorem seed_clock {q : ℕ} (a b : ZMod q) :
    K q (0, a) (0, b) = positive q ^ (a*b).val := by
  have origin : H 0 0 = 1 := by
    change root ^ 0 = 1
    exact pow_zero _
  change H 0 0 * positive q ^ (a*b).val = _
  rw [origin, one_mul]

private theorem winding {q r : ℕ} [NeZero q] (hq : 12 ∣ q) (s : Fin r) :
    let A := power (K q) r
    let a := flatWord q r
    let b := pulseWord q s
    A b b * A a a = positive q * (A b a * A a b) := by
  let : Fact (1 < q) :=
    ⟨lt_of_lt_of_le (by decide : 1 < 12) (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hq)⟩
  have a00 : power (K q) r (flatWord q r) (flatWord q r) = 1 := by
    simp only [power, Matrix.of_apply, flatWord, Function.const_apply,
      seed_clock, mul_zero, ZMod.val_zero,
      pow_zero, Finset.prod_const_one]
  have a10 : power (K q) r (pulseWord q s) (flatWord q r) = 1 := by
    simp only [power, Matrix.of_apply, pulseWord, flatWord, Function.const_apply,
      seed_clock, mul_zero,
      ZMod.val_zero, pow_zero, Finset.prod_const_one]
  have a01 : power (K q) r (flatWord q r) (pulseWord q s) = 1 := by
    simp only [power, Matrix.of_apply, pulseWord, flatWord, Function.const_apply,
      seed_clock, zero_mul,
      ZMod.val_zero, pow_zero, Finset.prod_const_one]
  have a11 : power (K q) r (pulseWord q s) (pulseWord q s) = positive q := by
    change (∏ t : Fin r, K q (pulseWord q s t) (pulseWord q s t)) = _
    rw [Finset.prod_eq_single s]
    · simp only [pulseWord, ite_true, seed_clock, one_mul, ZMod.val_one, pow_one]
    · intro t _ ne
      simp only [pulseWord, ite_eq_right ne, seed_clock, zero_mul, ZMod.val_zero, pow_zero]
    · intro bad
      exact (bad (Finset.mem_univ s)).elim
  simp only [a00, a10, a01, a11, mul_one]

/-- Positive ordinary powers of the actual printed K_q have exact phase level q. -/
theorem level_q (q : ℕ) [NeZero q] (hq : 12 ∣ q) (r : ℕ) (hr : 0 < r) :
    IsLeast (BHP3Printed.levels (power (K q) r)) q := by
  let a := flatWord q r
  let b := pulseWord q (⟨0, hr⟩ : Fin r)
  let A := power (K q) r
  have hb : BHP3Printed.BH A q := word_BH hq r
  have cross : A b b * A a a = positive q * (A b a * A a b) := winding hq ⟨0, hr⟩
  constructor
  · refine ⟨Nat.pos_of_ne_zero (NeZero.ne q), fun _ => 1, fun _ => 1,
      fun _ => by simp, fun _ => by simp, ?_⟩
    have same : (Matrix.of fun i j => (1 : ℂ) * A i j * 1) = A := by
      apply Matrix.ext
      intro i j
      change (1 : ℂ) * A i j * 1 = A i j
      rw [one_mul, mul_one]
    change BHP3Printed.BH (Matrix.of fun i j => (1 : ℂ) * A i j * 1) q
    rw [same]
    exact hb
  · intro k hk
    obtain ⟨pos, f, g, _, _, phased⟩ := hk
    exact Nat.le_of_dvd pos (forced_order (clock_root q) a b a b cross f g k phased.2.2)

end BHP9.Printed.ExactLevel
