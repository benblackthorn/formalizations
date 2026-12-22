module

public import PEBookResults
import PEDensePowerBudget

/-! # Complex weights at zeros of the denominator -/

public section
noncomputable section

namespace PolylogExtractors.Dense.Weil

open Polynomial Finset Classical

/-- Keep the prescribed signs where `W` is nonzero. Among assignments of modulus at
    most one at the zeros of `W`, a common real sign maximizes the modulus of the sum. -/
theorem character_sum_complex {F : Type} [Field F] [Fintype F] [CharP F 2]
    {ν j : ℕ} {P W : F[X]} {x : F} (hQ : Fintype.card F = 2^ν) (hj : 1 ≤ j)
    (hP : P.natDegree ≤ j) (hW : W.natDegree ≤ j)
    (hx : rootMultiplicity x W = 1) (hne : eval x P ≠ 0)
    (u : F → ℂ) (hu : ∀ z, ‖u z‖ ≤ 1)
    (hs : ∀ z, eval z W ≠ 0 → u z = (sign (tr ν (eval z P / eval z W) = 0) : ℂ)) :
    ‖∑ z, u z‖ ≤ 86*(root ν:ℝ)*j := by
  let pole (z : F) := eval z W = 0
  let E := univ.filter pole
  let N := univ.filter fun z => ¬pole z
  let f (z : F) := sign (tr ν (eval z P / eval z W) = 0)
  let a := ∑ z ∈ N, f z
  let v (z : F) := if pole z then sign (0 ≤ a) else f z
  have unit (p : Prop) : |sign p| ≤ 1 := by
    unfold sign
    split <;> norm_num
  have hv : Weight v := by
    intro z
    unfold v
    split <;> exact unit _
  have realBound := character_sum hQ hj hP hW hx hne v hv (fun z hz => ite_eq_right hz)
  have realPoles : (∑ z ∈ E, v z) = (E.card : ℝ) * sign (0 ≤ a) := by
    calc
      _ = ∑ _z ∈ E, sign (0 ≤ a) :=
        sum_congr rfl fun z hz => ite_eq_left (mem_filter.mp hz).2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have realRest : (∑ z ∈ N, v z) = a :=
    sum_congr rfl fun z hz => ite_eq_right (mem_filter.mp hz).2
  rw [← sum_filter_add_sum_filter_not univ pole v, realPoles, realRest] at realBound
  have aligned : (E.card : ℝ) + |a| ≤ 86*(root ν:ℝ)*j := by
    refine le_trans ?_ realBound
    by_cases ha : 0 ≤ a
    · rw [sign, ite_eq_left ha, mul_one, abs_of_nonneg ha]
      exact le_abs_self _
    · rw [sign, ite_eq_right ha, mul_neg_one, abs_of_neg (lt_of_not_ge ha)]
      simpa only [neg_add, neg_neg] using neg_le_abs (-(E.card : ℝ) + a)
  have complexPoles : ‖∑ z ∈ E, u z‖ ≤ (E.card : ℝ) := by
    calc
      _ ≤ ∑ _z ∈ E, (1 : ℝ) := norm_sum_le_of_le _ fun z _ => hu z
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
  have complexRest : (∑ z ∈ N, u z) = (a : ℂ) := by
    unfold a
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun z hz => hs z (mem_filter.mp hz).2
  rw [← sum_filter_add_sum_filter_not univ pole u, complexRest]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (add_le_add complexPoles le_rfl).trans aligned

end PolylogExtractors.Dense.Weil
