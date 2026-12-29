module

public import Cyc22TwelveEightOmissions
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Push the ten signed rational coefficients through each actual, possibly zero, frequency map. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Rational mass at exponent j, retaining collisions at z = 0. -/
@[expose] noncomputable def grouped (V : Shore) (h z j : F) : ℚ :=
  ∑ v : F, if -(z * v) = j then shade V h v else 0

theorem grouped_total (V : Shore) (h z : F) :
    (∑ j : F, grouped V h z j) = ∑ v : F, shade V h v := by
  unfold grouped
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp

theorem grouped_value (q : C22ProjectiveRoot) (V : Shore) (h z : F) :
    (∑ j : F, algebraMap ℚ ℂ (grouped V h z j) * phase q j) = response q V h z := by
  simp only [grouped, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm, response]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_eq_single (-(z * v))]
  · simp
  · intro j _ nj
    rw [ite_eq_right (Ne.symm nj), map_zero, zero_mul]
  · exact fun n => (n (Finset.mem_univ _)).elim

theorem grouped_at (V : Shore) (h : F) {z : F} (hz : z ≠ 0) (v : F) :
    grouped V h z (-(z * v)) = shade V h v := by
  rw [grouped, Finset.sum_eq_single v]
  · simp
  · intro u _ ne
    have n : -(z * u) ≠ -(z * v) := fun e =>
      ne (mul_left_cancel₀ hz (by simpa only [neg_neg] using congrArg (fun w : F => -w) e))
    rw [ite_eq_right n]
  · exact fun n => (n (Finset.mem_univ _)).elim

theorem grouped_zero (V : Shore) (h : F) {j : F} (hj : j ≠ 0) :
    grouped V h 0 j = 0 := by
  simp [grouped, Ne.symm hj]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
