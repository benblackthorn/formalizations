module

public import ConductorDescent.Interval.PrismCharacters
public import ConductorDescent.Interval.MomentColour

/-!
# The two Fourier values of a grade

A projected column contributes one product for each
source grade. The reverse factor uses both inverse
characters. The grade subtraction supplies a borrow.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- Time transform of one colour. -/
@[expose]
noncomputable def value (A : Grid) (i c : Fin 7) : R :=
  ∑ y, tau y * (A y (join i c) : R)

/-- Time transform with the reverse character. -/
@[expose]
noncomputable def dual (A : Grid) (i c : Fin 7) : R :=
  ∑ y, tau y⁻¹ * (A y (join i c) : R)

/-- Fourier value of a grade at the given colour frequency. -/
@[expose]
noncomputable def direct (A : Grid) (i j : Fin 7) : R :=
  ∑ c, chi j c * value A i c

/-- Corresponding value for both reverse characters. -/
@[expose]
noncomputable def reverse (A : Grid) (i j : Fin 7) : R :=
  ∑ c, chi (-j) c * dual A i c

/-- Weighted lag and colour sum on one grade difference. -/
@[expose]
noncomputable def column (A : Grid) (d j : Fin 7) : R :=
  ∑ h, tau h⁻¹ * ∑ c, chi j c * (mass A h (join d c) : R)

open Moment (borrow subtract)

private theorem pair (A : Grid) (i k t j : Fin 7) :
    (∑ h, tau h⁻¹ * ∑ c, chi j c * ∑ u, ∑ y,
      (A y (join i u) : R) * (A (y*h) (join k (u+t-c)) : R)) =
    chi j t * (direct A i j * reverse A k j) := by
  simp only [direct, reverse, value, dual, mul_sum, sum_mul]
  conv_lhs =>
    enter [2, h]
    rw [sum_comm]
  rw [sum_comm]
  conv_rhs =>
    enter [2, c]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_lhs =>
    enter [2, h]
    rw [← Equiv.sum_comp (Equiv.subLeft (u+t))]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft y⁻¹)]
  refine sum_congr rfl fun z _ => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, chi_sub, chi_add,
    show (Equiv.mulLeft y⁻¹) z = y⁻¹*z by rfl,
    mul_inv_cancel_left, tau_div]
  ring

theorem expand (A : Grid) (d j : Fin 7) :
    column A d j = ∑ i, chi j (borrow i d) * (direct A i j * reverse A (i-d) j) := by
  have entries (h : Nine.Three) (c : Fin 7) :
      (mass A h (join d c) : R) =
        ∑ i, ∑ u, ∑ y, (A y (join i u) : R) *
          (A (y*h) (join (i-d) (u + borrow i d - c)) : R) := by
    rw [mass, ← Equiv.sum_comp digits, Fintype.sum_prod_type]
    simp only [digits, Equiv.coe_fn_mk, subtract, Nat.cast_sum, Nat.cast_mul]
  simp only [column, entries, mul_sum]
  conv_lhs =>
    enter [2, h]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simpa only [mul_sum] using pair A i (i-d) (borrow i d) j

end ConductorDescent.Interval.Prism
