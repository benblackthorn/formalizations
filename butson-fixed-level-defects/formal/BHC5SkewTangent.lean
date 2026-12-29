module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.NhdsWithin

import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Separation.Hausdorff

public section

/-! Real moving quotients at I. No determinant or connectedness condition.
Only the actual curve is required to be unitary, not its affine tangent. -/

noncomputable section
open Filter
open scoped Topology
namespace Butson.SheetMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem unitary_tangent_skew (γ : ℝ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ)
    (base : γ 0 = 1)
    (velocity : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (γ t - γ 0))
      (𝓝[≠] (0 : ℝ)) (𝓝 X))
    (unitary : ∀ᶠ t in 𝓝[≠] (0 : ℝ), γ t * (γ t).conjTranspose = 1) :
    X.conjTranspose = -X := by
  let B := fun t : ℝ => (t : ℂ)⁻¹ • (γ t - γ 0)
  let F := fun p : Matrix ι ι ℂ × ℂ => p.1 + (1 + p.2 • p.1) * p.1.conjTranspose
  have cf : Continuous F := by
    have fst : Continuous (fun p : Matrix ι ι ℂ × ℂ => p.1) := continuous_fst
    have snd : Continuous (fun p : Matrix ι ι ℂ × ℂ => p.2) := continuous_snd
    have aff : Continuous (fun p : Matrix ι ι ℂ × ℂ => 1 + p.2 • p.1) := by
      apply continuous_matrix
      intro i j
      change Continuous fun p : Matrix ι ι ℂ × ℂ =>
        (1 : Matrix ι ι ℂ) i j + p.2 * p.1 i j
      exact continuous_const.add (snd.mul (fst.matrix_elem i j))
    apply continuous_matrix
    intro i j
    exact (fst.matrix_elem i j).add ((aff.matrix_mul fst.matrix_conjTranspose).matrix_elem i j)
  have hz : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0)
  have lim : Tendsto (fun t => F (B t, (t : ℂ))) (𝓝[≠] (0 : ℝ)) (𝓝 (F (X, 0))) :=
    (cf.tendsto (X, (0 : ℂ))).comp (velocity.prodMk_nhds hz)
  have nz : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 :=
    eventually_mem_nhdsWithin (s := ({(0 : ℝ)} : Set ℝ)ᶜ)
  have van : (fun t => F (B t, (t : ℂ))) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun _ => (0 : Matrix ι ι ℂ)) := by
    refine (nz.and unitary).mono ?_
    rintro t ⟨ht, h⟩
    have ne := Complex.ofReal_ne_zero.mpr ht
    have he : 1 + (t : ℂ) • B t = γ t := by
      unfold B
      rw [smul_smul, mul_inv_cancel₀ ne, one_smul, base, add_comm, sub_add_cancel]
    rw [← he, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, mul_add,
      mul_one, Matrix.mul_smul, add_assoc, ← smul_add] at h
    have zero : (t : ℂ) • F (B t, (t : ℂ)) = 0 :=
      add_left_cancel (h.trans (add_zero _).symm)
    have cancel := congrArg (fun M : Matrix ι ι ℂ => (t : ℂ)⁻¹ • M) zero
    simpa only [smul_smul, inv_mul_cancel₀ ne, one_smul, smul_zero] using cancel
  have key : F (X, 0) = 0 := tendsto_nhds_unique (lim.congr' van) tendsto_const_nhds
  simp only [F, zero_smul, add_zero, one_mul] at key
  rw [← sub_eq_zero, sub_neg_eq_add, add_comm]
  exact key

end Butson.SheetMeasure
end
