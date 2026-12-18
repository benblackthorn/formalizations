module

public import ConductorDescent.Statements.ShortConjugates
import ConductorDescent.Support.Transfer
import ConductorDescent.SmallNorm.RelativeValues
import ConductorDescent.SmallNorm.SliceEnergy
import ConductorDescent.Boundary.Roots
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The two formulas for the coefficient means

The primitive prime-power root need not generate the entire alphabet.
Its mth power has order v. When v occurs only once the zero frequency
is missing, so the second moment counts pairwise differences instead.
-/

public section

namespace ConductorDescent

open Boundary SmallNorm Finset

universe u

private theorem half_sum {v : ℕ} (f : Fin v → Fin v → ℝ)
    (symm : ∀ i j, f i j = f j i) (diag : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = 2 * ∑ i, ∑ j ∈ Ioi i, f i j := by
  let g := fun i j => if i < j then f i j else 0
  have split (i j) : f i j = g i j + g j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [g, h, h.not_gt]
    · simp [g, diag]
    · simp [g, h, h.not_gt, symm i j]
  have part (i) : (∑ j, g i j) = ∑ j ∈ Ioi i, f i j := by
    rw [← filter_lt_eq_Ioi, sum_filter]
  calc
    _ = ∑ i, ∑ j, (g i j + g j i) := sum_congr rfl fun i _ => sum_congr rfl fun j _ => split i j
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => g j i), two_mul]
      simp_rw [part]

/-- Each formula holds for the specified coefficients in their given number field. -/
theorem coefficient_means :
    ∀ (K : Type u) [Field K] [NumberField K] (ι : K →+* ℂ) (v m : ℕ),
      v.Prime → 0 < m → Odd (v * m) →
      ∀ ξ : ℂ, IsPrimitiveRoot ξ (v ^ ((v * m).factorization v)) →
      ∀ b : Fin v → K, (∀ i, ι (b i) ∈ AddSubgroup.closure (roots m)) →
        ‖∑ i, ξ ^ i.val * ι (b i)‖ ^ 2 = 2 →
        (v ∣ m → (∑ i, conjugateMean (b i)) = 2) ∧
        (¬ v ∣ m → (∑ i, ∑ j ∈ Ioi i, conjugateMean (b i - b j)) = 2 * (v - 1 : ℝ)) := by
  intro K _ _ ι v m hv hm _ ξ hξ b hb h
  let c := fun i => ι (b i)
  have two : wave c ξ * star (wave c ξ) = 2 := by
    have e : wave c ξ = ∑ i, ξ ^ i.val * ι (b i) :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, e, h]
    norm_num
  have size : (v*m).factorization v = 1 + m.factorization v := by
    rw [Nat.factorization_mul hv.ne_zero hm.ne', add_apply, hv.factorization_self]
  constructor
  · intro dv
    have letter : ξ ∈ roots (v*m) := letter_of_dvd (Nat.ordProj_dvd _ _) hξ.pow_eq_one
    have prim : IsPrimitiveRoot (ξ ^ m) v := by
      have pow : (ξ ^ m) ^ v = 1 := by rw [← pow_mul, mul_comm m, letter]
      have ne : ξ ^ m ≠ 1 := by
        rw [ne_eq, hξ.pow_eq_one_iff_dvd, hv.pow_dvd_iff_le_factorization hm.ne', size]
        omega
      exact IsPrimitiveRoot.iff_orderOf.mpr
        ((hv.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one pow)).resolve_left
          (mt orderOf_eq_one_iff.mp ne))
    have val := (repeated_values hv.pos hm dv hb letter prim two).2
    simpa only [Nat.cast_ofNat] using Support.sum_of_means (n := 2) hm ι b hb
      (by simpa only [Nat.cast_ofNat] using val)
  · intro nd
    rw [size, Nat.factorization_eq_zero_of_not_dvd nd, add_zero, pow_one] at hξ
    have freq := simple_values hv hm (hv.coprime_iff_not_dvd.mpr nd) hb hξ.pow_eq_one two
    have val := simple_energy hv.pos hξ freq
    let d := fun ij : Fin v × Fin v => b ij.1 - b ij.2
    have hd (i) : ι (d i) ∈ AddSubgroup.closure (roots m) := by
      rw [show d i = _ from rfl, map_sub]
      exact (AddSubgroup.closure _).sub_mem (hb _) (hb _)
    have tot := Support.sum_of_means (n := 4 * (v-1)) hm ι d hd (by
      simpa only [Fintype.sum_prod_type, d, map_sub] using val)
    rw [Fintype.sum_prod_type] at tot
    let f := fun i j => conjugateMean (b i - b j)
    have symm (i j) : f i j = f j i := by
      unfold f
      rw [← neg_sub (b j) (b i)]
      simp only [conjugateMean, map_neg, norm_neg]
    have diag (i) : f i i = 0 := by simp [f, conjugateMean]
    change (∑ i, ∑ j, f i j) = _ at tot
    rw [half_sum f symm diag, Nat.cast_mul, Nat.cast_sub hv.pos, Nat.cast_one] at tot
    change (∑ i, ∑ j ∈ Ioi i, f i j) = _
    norm_num at tot
    linarith only [tot]

theorem coefficient_means_statement : CoefficientMeans.{u} := coefficient_means

end ConductorDescent
