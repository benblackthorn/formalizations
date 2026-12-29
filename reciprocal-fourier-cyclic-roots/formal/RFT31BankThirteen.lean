module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

public section

/- Preselection proof candidate. No table traversal or decision on masks. -/
noncomputable section

namespace RFT31.CyclotomicBank

/-- Thirteen coefficient slots indexed from zero. -/
abbrev Slot := Fin 13
/-- Rational coefficients on the thirteen slots. -/
abbrev Bank := Slot → ℚ

/-- Sum of the powers with the specified rational coefficients. -/
@[expose] def value (y : ℂ) (a : Bank) : ℂ :=
  ∑ i : Slot, a i • y ^ i.val

theorem first_twelve {y : ℂ} (hy : IsPrimitiveRoot y 13) :
    LinearIndependent ℚ (fun i : Fin 12 => y ^ i.val) := by
  have hp : Nat.Prime 13 := by decide
  have hd : (minpoly ℚ y).natDegree = 12 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hy (by norm_num),
      Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hl := linearIndependent_pow (K := ℚ) y
  rw [hd] at hl
  exact hl

theorem thirteen_zero {y : ℂ} (hy : IsPrimitiveRoot y 13) :
    (∑ i : Slot, y ^ i.val) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => y ^ k) 13]
  exact hy.geom_sum_eq_zero (by norm_num)

/-- Compare every rational coefficient, retaining the allowable constant offset. -/
theorem flat {y : ℂ} (hy : IsPrimitiveRoot y 13) {a : Bank}
    (ha : value y a = 0) (i : Slot) : a i = a 0 := by
  have hs : (∑ j : Slot, (a j - a (Fin.last 12)) • y ^ j.val) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      thirteen_zero hy, smul_zero, sub_zero]
    exact ha
  rw [Fin.sum_univ_castSucc] at hs
  simp only [sub_self, zero_smul, add_zero] at hs
  have hl : ∀ j : Slot, a j = a (Fin.last 12) := by
    intro j
    by_cases hj : j.val < 12
    · let k : Fin 12 := ⟨j.val, hj⟩
      exact sub_eq_zero.mp ((linearIndependent_iff'.mp (first_twelve hy))
        Finset.univ (fun t => a t.castSucc - a (Fin.last 12)) hs k
        (Finset.mem_univ k))
    · have he : j = Fin.last 12 := by
        apply Fin.ext
        change j.val = 12
        have hj' : j.val < 13 := j.isLt
        omega
      rw [he]
  exact (hl i).trans (hl 0).symm

theorem sub_value (y : ℂ) (a b : Bank) :
    value y (fun i => a i - b i) = value y a - value y b := by
  simp only [value, sub_smul, Finset.sum_sub_distrib]

theorem bank_compare {y : ℂ} (hy : IsPrimitiveRoot y 13) {a b : Bank}
    (h : value y a = value y b) (i : Slot) :
    a i - b i = a 0 - b 0 :=
  flat hy (a := fun j => a j - b j)
    ((sub_value y a b).trans (sub_eq_zero.mpr h)) i

end RFT31.CyclotomicBank
