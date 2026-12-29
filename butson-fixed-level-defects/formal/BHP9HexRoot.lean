module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import BHT1RationalCyclotomic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex

public section

noncomputable section
namespace BHP9.Hexagon
open scoped ComplexConjugate

variable {z : ℂ}

theorem antipode (hz : IsPrimitiveRoot z 12) : z^6 = -1 := by
  have ne : z^6 ≠ 1 := fun e => (by decide : ¬ 12 ∣ 6) ((hz.pow_eq_one_iff_dvd 6).mp e)
  have h : (z^6-1)*(z^6+1) = 0 := by linear_combination hz.pow_eq_one
  have k := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne)
  linear_combination k

theorem quartic (hz : IsPrimitiveRoot z 12) : z^4 = z^2-1 := by
  have ne : z^2+1 ≠ 0 := by
    intro e
    have h : z^4 = 1 := by linear_combination (z^2-1)*e
    exact (by decide : ¬ 12 ∣ 4) ((hz.pow_eq_one_iff_dvd 4).mp h)
  have h : (z^2+1)*(z^4-z^2+1) = 0 := by linear_combination (antipode hz)
  have k := (mul_eq_zero.mp h).resolve_left ne
  linear_combination k

theorem unit (hz : IsPrimitiveRoot z 12) : z * conj z = 1 := by
  rw [Complex.mul_conj', hz.norm'_eq_one (by decide)]
  simp

theorem reflected (hz : IsPrimitiveRoot z 12) : conj (z^2) = 1-z^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (hz.ne_zero (by decide)))
  rw [map_pow, ← mul_pow, unit hz, one_pow]
  linear_combination (quartic hz)

private theorem separate (hz : IsPrimitiveRoot z 12) (a b : ℤ)
    (h : (a : ℂ) + (b : ℂ) * z^2 = 0) : a = 0 ∧ b = 0 := by
  have nc : z^2 ≠ conj (z^2) := by
    intro e
    have h4 : z^4 = 1 := by
      calc
        _ = z^2 * z^2 := by ring
        _ = z^2 * conj (z^2) := congrArg (fun y => z^2 * y) e
        _ = 1 := by rw [map_pow, ← mul_pow, unit hz, one_pow]
    exact (by decide : ¬ 12 ∣ 4) ((hz.pow_eq_one_iff_dvd 4).mp h4)
  have k := congrArg (starRingEnd ℂ) h
  simp only [map_add, map_intCast, map_mul, map_zero] at k
  have u : (b:ℂ)*(z^2-conj (z^2)) = 0 := by linear_combination h - k
  have b0 := (mul_eq_zero.mp u).resolve_right (sub_ne_zero.mpr nc)
  have a0 : (a:ℂ) = 0 := by simpa only [b0,zero_mul,add_zero] using h
  exact ⟨by exact_mod_cast a0, by exact_mod_cast b0⟩

/- Evaluation at -z = z^7 splits the two parity classes. -/
theorem independent (hz : IsPrimitiveRoot z 12) (a b c d : ℤ)
    (h : (a:ℂ) + (b:ℂ)*z + (c:ℂ)*z^2 + (d:ℂ)*z^3 = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have h7 : z^7 = -z := by rw [pow_succ, antipode hz]; ring
  have hh : IsPrimitiveRoot (-z) 12 := by
    rw [← h7]
    exact hz.pow_of_coprime 7 (by decide)
  let P : Polynomial ℚ :=
    (a : Polynomial ℚ) + (b : Polynomial ℚ)*Polynomial.X +
      (c : Polynomial ℚ)*Polynomial.X^2 + (d : Polynomial ℚ)*Polynomial.X^3
  have ev (x : ℂ) : Polynomial.aeval x P =
      (a:ℂ) + (b:ℂ)*x + (c:ℂ)*x^2 + (d:ℂ)*x^3 := by
    simp only [P, map_add, map_mul, map_pow, map_intCast, Polynomial.aeval_X]
  have k := (BHT1Rational.same_zero (by decide : 0 < 12) hz hh P).mp ((ev z).trans h)
  rw [ev] at k
  have evn := separate hz a c (by linear_combination (h + k)/2)
  have t : z * ((b:ℂ) + (d:ℂ)*z^2) = 0 := by linear_combination (h - k)/2
  have odd := separate hz b d ((mul_eq_zero.mp t).resolve_left (hz.ne_zero (by decide)))
  exact ⟨evn.1,odd.1,evn.2,odd.2⟩

end BHP9.Hexagon
