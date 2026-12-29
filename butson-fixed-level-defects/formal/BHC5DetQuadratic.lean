module

public import BHC5DetSlope

import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Algebra.Monoid

public section

/-! Compute the second principal-minor sum from det(I+tX)det(I-tX).
Cancellation takes place only off zero; both tails are jointly continuous. -/

noncomputable section
open Filter
open scoped Topology
namespace Butson.SheetMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem continuous_detTail :
    Continuous (fun p : Matrix ι ι ℂ × ℂ => detTail p.1 p.2) := by
  let M := fun (B : Matrix ι ι ℂ) (m : ℕ) =>
    ∑ s ∈ (Finset.univ : Finset ι).powersetCard m,
      (B.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det
  have first : Continuous (fun p : Matrix ι ι ℂ × ℂ => p.1) := continuous_fst
  have last : Continuous (fun p : Matrix ι ι ℂ × ℂ => p.2) := continuous_snd
  have cm (m : ℕ) : Continuous (fun p : Matrix ι ι ℂ × ℂ => M p.1 m) := by
    unfold M
    refine continuous_finsetSum (f := fun s : Finset ι => fun p : Matrix ι ι ℂ × ℂ =>
      (p.1.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det)
      ((Finset.univ : Finset ι).powersetCard m) ?_
    intro s _
    exact (first.matrix_submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).matrix_det
  simp only [detTail_eq_principal_sum]
  change Continuous (fun p : Matrix ι ι ℂ × ℂ =>
    ∑ k ∈ Finset.range (Fintype.card ι + 1), M p.1 (k + 1 + 1) * p.2 ^ k)
  refine continuous_finsetSum (f := fun k : ℕ => fun p : Matrix ι ι ℂ × ℂ =>
    M p.1 (k + 1 + 1) * p.2 ^ k) (Finset.range (Fintype.card ι + 1)) ?_
  intro k _
  exact (cm (k + 1 + 1)).mul (last.pow k)

private theorem pair_tail (X : Matrix ι ι ℂ) (t : ℂ) (ht : t ≠ 0) :
    detTail X t + detTail X (-t) - detSlope X t * detSlope X (-t) =
      -detSlope (X ^ 2) (-(t ^ 2)) := by
  have prod : Matrix.det (1 + t • X) * Matrix.det (1 + (-t) • X) =
      Matrix.det (1 + (-(t ^ 2)) • (X ^ 2)) := by
    rw [← Matrix.det_mul]
    apply congrArg Matrix.det
    rw [add_mul, one_mul, mul_add, mul_one, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, neg_mul, ← pow_two, ← pow_two, neg_smul, add_assoc,
      ← add_assoc (-(t • X)), neg_add_cancel, zero_add]
  rw [det_expansion, det_expansion, det_expansion] at prod
  apply mul_right_cancel₀ (pow_ne_zero 2 ht)
  calc
    _ = (1 + detSlope X t * t) * (1 + detSlope X (-t) * (-t)) - 1 := by
      unfold detSlope
      ring
    _ = _ := by rw [prod]; ring

theorem detTail_zero (X : Matrix ι ι ℂ) :
    2 * detTail X 0 = X.trace ^ 2 - (X ^ 2).trace := by
  have hz : Tendsto (fun t : ℂ => t) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hn : Tendsto (fun t : ℂ => -t) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa only [neg_zero] using hz.neg
  have hq : Tendsto (fun t : ℂ => -(t ^ 2)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa only [pow_two, mul_zero, neg_zero] using (hz.mul hz).neg
  have ds (A : Matrix ι ι ℂ) (f : ℂ → ℂ)
      (hf : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 0)) :
      Tendsto (fun t => detSlope A (f t)) (𝓝[≠] (0 : ℂ)) (𝓝 (detSlope A 0)) := by
    have ha : Tendsto (fun _ : ℂ => A) (𝓝[≠] (0 : ℂ)) (𝓝 A) := tendsto_const_nhds
    exact (continuous_detSlope.tendsto (A, (0 : ℂ))).comp (ha.prodMk_nhds hf)
  have dt (f : ℂ → ℂ) (hf : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 0)) :
      Tendsto (fun t => detTail X (f t)) (𝓝[≠] (0 : ℂ)) (𝓝 (detTail X 0)) := by
    have ha : Tendsto (fun _ : ℂ => X) (𝓝[≠] (0 : ℂ)) (𝓝 X) := tendsto_const_nhds
    exact (continuous_detTail.tendsto (X, (0 : ℂ))).comp (ha.prodMk_nhds hf)
  have lim := ((dt _ hz).add (dt _ hn)).sub ((ds X _ hz).mul (ds X _ hn))
  have nz : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 :=
    eventually_mem_nhdsWithin (s := ({(0 : ℂ)} : Set ℂ)ᶜ)
  have eq : (fun t : ℂ => detTail X t + detTail X (-t) - detSlope X t * detSlope X (-t))
      =ᶠ[𝓝[≠] (0 : ℂ)] (fun t => -detSlope (X ^ 2) (-(t ^ 2))) :=
    nz.mono (fun t ht => pair_tail X t ht)
  have key := tendsto_nhds_unique (lim.congr' eq) (ds (X ^ 2) _ hq).neg
  simp only [detSlope, mul_zero, add_zero] at key
  calc
    _ = (detTail X 0 + detTail X 0 - X.trace * X.trace) + X.trace * X.trace := by ring
    _ = _ := by rw [key]; ring

end Butson.SheetMeasure
end
