module

public import ConductorDescent.Statements.ResidueWords
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Time inversion in characteristic five

On the group of order 29 the seventh iterate of Frobenius reverses time. A word
orthogonal to all its translates would therefore have a vanishing power. Applying
the same iterate twice recovers the original word.
-/

public section

namespace ConductorDescent

open MonoidAlgebra

private abbrev TimeRing := MonoidAlgebra (ZMod 5) (CyclicTime 29)

private noncomputable def timePolynomial (u : ResidueWord) : TimeRing :=
  ∑ x, single x (u x)

private theorem time_coefficient (u : ResidueWord) (t : CyclicTime 29) :
    (timePolynomial u).coeff t = u t := by
  simp [timePolynomial, coeff_sum, Finsupp.single_apply]

private theorem time_inverse (t : CyclicTime 29) : t ^ (5 ^ 7) = t⁻¹ := by
  have h : t ^ 29 = 1 := by
    simpa only [CyclicTime, Fintype.card_multiplicative, ZMod.card] using
      (pow_card_eq_one (x := t))
  rw [pow_eq_pow_mod _ h, show 5 ^ 7 % 29 = 28 by decide]
  exact inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact h) |>.symm

private theorem frobenius_digits (a : ZMod 5) (n : ℕ) : a ^ (5 ^ n) = a := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction n with
  | zero => rw [pow_zero, pow_one]
  | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

private theorem frobenius_time (u : ResidueWord) (n : ℕ) :
    (timePolynomial u) ^ (5 ^ n) = ∑ x, single (x ^ (5 ^ n)) (u x) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : CharP TimeRing 5 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 5) TimeRing).injective 5
  rw [← iterateFrobenius_def, timePolynomial, map_sum]
  simp only [iterateFrobenius_def, single_pow, frobenius_digits]

/-- A residue word on the cyclic group of order 29 with all autocorrelations
zero modulo five is itself zero. This includes the lag at the identity. -/
theorem zero_of_all_translates (u : ResidueWord)
    (h : ∀ t, ∑ x, u x * u (x * t) = 0) : ∀ x, u x = 0 := by
  have hz : timePolynomial u ^ (5 ^ 7 + 1) = 0 := by
    rw [pow_succ, frobenius_time, Finset.sum_mul]
    simp_rw [time_inverse]
    apply MonoidAlgebra.ext
    ext t
    rw [coeff_sum, sum_apply]
    simp only [coeff_single_mul_apply, inv_inv, time_coefficient, coeff_zero,
      zero_apply, h]
  have hh := pow_eq_zero_of_le (show 5 ^ 7 + 1 ≤ 5 ^ 7 * 5 ^ 7 by decide) hz
  rw [← pow_add, frobenius_time] at hh
  simp only [pow_add, pow_mul, time_inverse, inv_inv] at hh
  change timePolynomial u = 0 at hh
  intro x
  rw [← time_coefficient u, hh, coeff_zero, zero_apply]

end ConductorDescent
