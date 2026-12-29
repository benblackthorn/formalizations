module

public import BHT1HaarRanks
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

/- The same finite Gram form controls the strict peak and the two
   averaged cosets. No determinant or diagonalization hypothesis. -/
namespace Butson.TensorScale.Index

open scoped ComplexConjugate

variable {J : Type*} [Fintype J]

/-- Hermitian pairing linear in its first argument. -/
@[expose] noncomputable def gram (v w : J → ℂ) : ℂ := ∑ i, v i * conj (w i)

theorem deviation (v w : J → ℂ) :
    (∑ i, ‖v i - w i‖^2) =
    (gram v v).re + (gram w w).re - 2 * (gram v w).re := by
  simp only [gram,Complex.re_sum]
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.mul_conj,Complex.mul_conj,Complex.ofReal_re,Complex.ofReal_re]

theorem gram_le (v w : J → ℂ) :
    2 * (gram v w).re ≤ (gram v v).re + (gram w w).re := by
  apply sub_nonneg.mp
  rw [← deviation]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem scaled (v w : J → ℂ) (u z : ℂ) :
    gram (fun i => u*v i) (fun i => z*w i) = u * conj z * gram v w := by
  unfold gram
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Vectorize the matrix in column-first order. -/
@[expose] def cells (A : Matrix ι ι ℂ) (p : ι × ι) := A p.2 p.1

omit [DecidableEq ι] in
theorem gram_cells (A B : Matrix ι ι ℂ) :
    gram (cells A) (cells B) = (star B * A).trace := by
  rw [gram,Fintype.sum_prod_type]
  change (∑ i, ∑ j, A j i * conj (B j i)) = ∑ i, (star B * A) i i
  simp only [Matrix.star_eq_conjTranspose,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Complex.star_def]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem matrix_spread (A : Matrix ι ι ℂ) (hu : A ∈ unitary (Matrix ι ι ℂ))
    {z : ℂ} (mean : A.trace = (Fintype.card ι : ℂ)*z) :
    (∑ p, ‖cells A p - z * cells 1 p‖^2) =
      (Fintype.card ι : ℝ) * (1 - mass z) := by
  have self : gram (cells A) (cells A) = (Fintype.card ι : ℂ) := by
    rw [gram_cells,(Unitary.mem_iff.mp hu).1,Matrix.trace_one]
  have other : gram (fun p : ι × ι => z * cells 1 p) (fun p => z * cells 1 p) =
      (Fintype.card ι : ℂ) * (mass z : ℂ) := by
    rw [scaled,gram_cells,star_one,one_mul,Matrix.trace_one,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,mul_comm]; rfl
  have cross : gram (cells A) (fun p => z * cells 1 p) =
      (Fintype.card ι : ℂ) * (mass z : ℂ) := by
    have e := scaled (cells A) (cells 1) 1 z
    simp only [one_mul,gram_cells,star_one] at e
    rw [e,mean,show conj z * ((Fintype.card ι : ℂ) * z) =
      (Fintype.card ι : ℂ) * (z * conj z) by ring,
      Complex.mul_conj,Complex.normSq_eq_norm_sq]; rfl
  rw [deviation,self,other,cross,← Complex.ofReal_natCast,← Complex.ofReal_mul]
  simp only [Complex.ofReal_re]
  ring

variable {G : Type*} [Group G]

theorem strict_peak [Nonempty ι] (A : G →* Matrix ι ι ℂ)
    (unit : ∀ x, A x ∈ unitary (Matrix ι ι ℂ))
    (fixed : ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ x, (A x).mulVec v = v)
    (faithful : Function.Injective A) (x : G) :
    mass (traceValue A x) ≤ 1 ∧ (mass (traceValue A x) = 1 ↔ x = 1) := by
  let z := traceValue A x
  have hd : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast (Fintype.card_pos (α := ι))
  have dn : (Fintype.card ι : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := ι)).ne'
  have ht : (A x).trace = (Fintype.card ι : ℂ)*z := by
    unfold z traceValue
    rw [mul_comm,div_mul_cancel₀ _ dn]
  have eq := matrix_spread (A x) (unit x) ht
  constructor
  · have n : 0 ≤ (Fintype.card ι : ℝ) * (1 - mass z) := by
      rw [← eq]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_contra bad
    exact (not_lt_of_ge n) (mul_neg_of_pos_of_neg hd (sub_neg.mpr (lt_of_not_ge bad)))
  constructor
  · intro high
    change mass z = 1 at high
    rw [high,sub_self,mul_zero] at eq
    have sc : A x = z • (1 : Matrix ι ι ℂ) := by
      apply Matrix.ext
      intro i j
      have e : ‖cells (A x) (j,i) - z * cells 1 (j,i)‖^2 ≤ 0 :=
        (Finset.single_le_sum (f := fun p => ‖cells (A x) p - z * cells 1 p‖^2)
          (fun p _ => sq_nonneg _) (Finset.mem_univ (j,i))).trans_eq eq
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm e (sq_nonneg _))))
    obtain ⟨v,nv,hv⟩ := fixed
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      apply nv
      exact funext fun i => Classical.byContradiction fun hn => h ⟨i,hn⟩
    have f := hv x
    rw [sc,Matrix.smul_mulVec,Matrix.one_mulVec] at f
    have ze : z = 1 := mul_right_cancel₀ hi
      ((show z * v i = v i from congrFun f i).trans (one_mul _).symm)
    apply faithful
    rw [sc,ze,one_smul,map_one]
  · rintro rfl
    rw [traceValue,map_one,Matrix.trace_one,div_self dn,mass,norm_one,one_pow]

end Butson.TensorScale.Index
