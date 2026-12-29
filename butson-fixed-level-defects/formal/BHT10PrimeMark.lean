module

public import Mathlib.Algebra.Field.ZMod
public import BHP8ScaleConstants

public section

/- Literal positive-exponent character for the prime inversion family. -/
noncomputable section
open scoped ComplexConjugate

namespace BHT10.Fourier

open BHPrintedPair.P8 (positive)

/-- Positive prime-order additive character in the physical row equations. -/
@[expose] def mark {p : ℕ} (x : ZMod p) : ℂ := positive p ^ x.val

theorem mark_zero (p : ℕ) : mark (0 : ZMod p) = 1 := by
  rw [mark, ZMod.val_zero, pow_zero]

private theorem zeta_conj (p : ℕ) : positive p * conj (positive p) = 1 := by
  rw [positive, ← Complex.exp_conj, ← Complex.exp_add]
  have h : conj (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) := by
    simp [div_eq_mul_inv, map_ofNat]
  rw [h, add_neg_cancel, Complex.exp_zero]

variable {p : ℕ} [Fact p.Prime]

theorem primitive (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (positive p) p :=
  Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero

theorem denom (p : ℕ) [Fact p.Prime] : (p : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

theorem mark_add (x y : ZMod p) : mark (x + y) = mark x * mark y := by
  unfold mark
  rw [ZMod.val_add, ← pow_add]
  generalize x.val + y.val = n
  calc
    _ = positive p ^ (n % p) * (positive p ^ p) ^ (n / p) := by
      rw [(primitive p).pow_eq_one, one_pow, mul_one]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

theorem mark_conj (x : ZMod p) : conj (mark x) = mark (-x) := by
  have a : mark x * conj (mark x) = 1 := by
    rw [mark, map_pow, ← mul_pow, zeta_conj, one_pow]
  have b : mark x * mark (-x) = 1 := by rw [← mark_add, add_neg_cancel, mark_zero]
  have nx : mark x ≠ 0 := by
    intro h
    rw [h, zero_mul] at a
    exact zero_ne_one a
  exact mul_left_cancel₀ nx (a.trans b.symm)

theorem nontrivial {x : ZMod p} (hx : x ≠ 0) : mark x ≠ 1 := by
  intro h
  have d := ((primitive p).pow_eq_one_iff_dvd x.val).1 h
  exact hx ((ZMod.natCast_zmod_val x).symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 d))

theorem ortho (u : ZMod p) :
    (∑ x : ZMod p, mark (x * u)) = if u = 0 then (p : ℂ) else 0 := by
  by_cases hu : u = 0
  · subst u
    simp [mark_zero, ZMod.card]
  rw [ite_eq_right hu]
  let e : ZMod p ≃ ZMod p :=
    { toFun := fun x => x + 1
      invFun := fun x => x - 1
      left_inv := fun x => add_sub_cancel_right x 1
      right_inv := fun x => sub_add_cancel x 1 }
  have h := Equiv.sum_comp e (fun x => mark (x * u))
  change (∑ x : ZMod p, mark ((x + 1) * u)) = ∑ x : ZMod p, mark (x * u) at h
  simp only [add_mul, one_mul, mark_add, ← Finset.sum_mul] at h
  have z : (∑ x : ZMod p, mark (x * u)) * (mark u - 1) = 0 := by
    rw [mul_sub, mul_one, h, sub_self]
  exact (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr (nontrivial hu))

end BHT10.Fourier
