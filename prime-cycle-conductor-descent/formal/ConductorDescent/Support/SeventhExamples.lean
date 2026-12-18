module

public import ConductorDescent.Statements.ShortConjugates
public import Mathlib.NumberTheory.Cyclotomic.Basic
import ConductorDescent.Support.Mean
import ConductorDescent.Support.Coefficients
import ConductorDescent.Support.Sevens
import ConductorDescent.Boundary.Roots
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Tactic.Ring

/-!
# A triple of seventh roots with squared norm two
-/

public section

namespace ConductorDescent.Examples

open Boundary Finset

/-- The strict inequality already occurs for rational integers. -/
theorem strict_at_two : 1 < conjugateMean (2 : ℚ) := by
  obtain ⟨lo,eq⟩ := mean_square ℚ 2 (by
    simpa using (isIntegral_natCast (R := ℤ) (B := ℚ) 2))
    (by norm_num)
  refine lo.lt_of_ne (fun h => ?_)
  obtain ⟨n,hn,he⟩ := eq.mp h.symm
  exact (one_lt_pow₀ (by norm_num : 1 < (2:ℚ)) hn.ne').ne he.symm

private theorem triple {z : ℂ} (hz : IsPrimitiveRoot z 7) :
    ‖1 + z + z ^ 3‖ ^ 2 = 2 := by
  have g := hz.geom_sum_eq_zero (by decide)
  simp only [show (7:ℕ) = 6 + 1 from rfl, sum_range_succ, sum_range_zero,
    zero_add, pow_zero, pow_one] at g
  have h : z ^ 7 = 1 := hz.pow_eq_one
  have u : star z = z ^ 6 := by
    rw [Boundary.star_eq_inv (k := 7) (by decide) hz.pow_eq_one]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ']
    exact h
  have v : star (z ^ 3) = z ^ 4 := by
    rw [Boundary.star_eq_inv (k := 7) (by decide) (letter_pow hz.pow_eq_one)]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add]
    exact h
  apply Complex.ofReal_injective
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
    star_add, star_add, star_one, u, v, Complex.ofReal_ofNat]
  calc
    _ = 2 + (1 + z + z^2 + z^3 + z^4 + z^5 + z^6) + (2 + z^2) * (z^7 - 1) := by ring
    _ = 2 := by rw [g,h]; ring

private theorem triple_mem {z : ℂ} (h : IsPrimitiveRoot z 7) :
    1 + z + z ^ 3 ∈ AddSubgroup.closure (roots 7) := by
  have x : z ∈ roots 7 := h.pow_eq_one
  have a : (1:ℂ) ∈ roots 7 := one_pow 7
  exact (AddSubgroup.closure _).add_mem
    ((AddSubgroup.closure _).add_mem (AddSubgroup.subset_closure a)
      (AddSubgroup.subset_closure x))
    (AddSubgroup.subset_closure (letter_pow h.pow_eq_one))

/-- The seven-root branch is attained by a triple with all six nonzero differences. -/
theorem three_sevenths : NormTwoTypes 7 (1 + root 7 + root 7 ^ 3) := by
  have h := root_primitive 7 (by decide)
  exact vanishing_row_types.{0}.1 7 (by decide) (by decide) _ (triple_mem h) (triple h)

/-- The indicator of the three exponents in the triple. -/
def indicator (i : Fin 7) : ℚ := if i.val ∈ [0,1,3] then 1 else 0

/-- A simple prime with rational coefficients. -/
theorem seven_differences :
    (∑ i, ∑ j ∈ Ioi i, conjugateMean (indicator i - indicator j)) = 12 := by
  let b := indicator
  let ι := algebraMap ℚ ℂ
  have coeff (i) : ι (b i) ∈ AddSubgroup.closure (roots 1) := by
    unfold b indicator
    split
    · rw [map_one]
      exact AddSubgroup.subset_closure (by change (1:ℂ) ^ 1 = 1; exact one_pow 1)
    rw [map_zero]
    exact zero_mem _
  have a : ‖∑ i : Fin 7, root 7 ^ i.val * ι (b i)‖ ^ 2 = 2 := by
    simpa [Fin.sum_univ_succ,b,indicator,add_assoc] using triple (root_primitive 7 (by decide))
  have h := coefficient_means ℚ ι 7 1 (by decide) (by decide) (by decide) (root 7)
    (by rw [show Nat.factorization (7*1) 7 = 1 by decide +kernel,pow_one]
        exact root_primitive _ (by decide)) b coeff a
  exact (h.2 (by decide)).trans (by norm_num)

/-- The same triple in the constant coefficient at a repeated prime. -/
theorem seven_repeated :
    ∃ z : CyclotomicField 7 ℚ, IsPrimitiveRoot z 7 ∧ conjugateMean (1 + z + z ^ 3) = 2 := by
  let K := CyclotomicField 7 ℚ
  let ι := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  have : IsCyclotomicExtension {7} ℚ K := by
    convert! CyclotomicField.isCyclotomicExtension 7 ℚ
  let z := IsCyclotomicExtension.zeta 7 ℚ K
  have hz : IsPrimitiveRoot (ι z) 7 :=
    (IsCyclotomicExtension.zeta_spec 7 ℚ K).map_of_injective ι.injective
  let b : Fin 7 → K := fun i => if i = 0 then 1 + z + z ^ 3 else 0
  have coeff (i) : ι (b i) ∈ AddSubgroup.closure (roots 7) := by
    unfold b
    split
    · simp only [map_add,map_one,map_pow]
      exact triple_mem hz
    rw [map_zero]
    exact zero_mem _
  have val : ‖∑ i : Fin 7, root 49 ^ i.val * ι (b i)‖ ^ 2 = 2 := by
    simpa [Fin.sum_univ_succ,b] using triple hz
  have h := coefficient_means K ι 7 7 (by decide) (by decide) (by decide) (root 49)
    (by rw [show Nat.factorization (7*7) 7 = 2 by decide +kernel]
        exact root_primitive _ (by decide)) b coeff val
  have zero : conjugateMean (0 : K) = 0 := by simp [conjugateMean]
  refine ⟨z,IsCyclotomicExtension.zeta_spec 7 ℚ K,?_⟩
  simpa [Fin.sum_univ_succ,b,zero] using h.1 dvd_rfl

end ConductorDescent.Examples
