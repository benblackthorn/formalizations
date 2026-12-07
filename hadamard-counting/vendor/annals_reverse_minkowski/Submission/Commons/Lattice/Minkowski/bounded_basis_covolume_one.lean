-- Modified for the Hadamard counting supplement. See PROVENANCE.md for the edits.
-- Modified for the Hadamard counting supplement to use notation for Euclidean space.
-- Modified for the Hadamard counting supplement. Empty sections removed.
-- Modified for the Hadamard counting supplement to resolve Lean build warnings.
/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.Commons.Lattice.SuccessiveMinima.Basic
public import Submission.Commons.Lattice.SuccessiveMinima.exact_realization
public import Submission.Commons.Lattice.Minkowski.minkowski_second_upper
public import Submission.Commons.Lattice.Minkowski.bounded_basis_of_bounded_realizers

@[expose] public section

open Module MeasureTheory Metric Set Submodule
open scoped ENNReal BigOperators
noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

namespace Commons.Lattice.Minkowski

open flagBasis

/-! # A bounded `ℤ`-basis for lattices of covolume one and minimum at least one

The theorem of this module (`bounded_basis_covolume_one`) states that for every rank `m`
there is a constant `C(m)` such that any full-rank `ℤ`-lattice `ℒ ≤ EuclideanSpace ℝ (Fin m)`
with covolume `1` and all nonzero vectors of norm `≥ 1` has a `ℤ`-basis whose vectors all
have norm `≤ C(m)`.

For `m > 0`, the lower bound on nonzero vector norms makes each successive minimum
at least one. Minkowski's second theorem then bounds the largest minimum by `A(m)`.
Exact realization supplies independent vectors `v₁, …, vₘ` of norm at most `R = A(m)`.

To extend a basis along the flag `W_t = span(v₁, …, v_t)`, choose a generator of
`ℒ ∩ W_{t+1}` modulo `ℒ ∩ W_t`. The perpendicular projection of `v_{t+1}` is a
nonzero integer multiple of the generator's perpendicular projection, so the latter
has norm at most `R`. Subtracting a lattice point of `W_t` found by rounding bounds
the component in `W_t` by `t R / 2`. The basis estimate used here gives the bound
`(2m + 1) A(m)`.
-/

-- =====================================================================
-- Part 1 : unit ball volume, and the bound on λ_m from Minkowski's 2nd theorem
-- =====================================================================

section BoundLambda

local notation "EuBB" m:arg => EuclideanSpace ℝ (Fin m)

lemma vol_unit_ball_pos {m : ℕ} (hm : 0 < m) :
    0 < (volume (Metric.closedBall (0 : EuBB m) 1)).toReal := by
  classical
  haveI : Nontrivial (EuBB m) := by
    refine ⟨⟨(EuclideanSpace.basisFun (Fin m) ℝ) ⟨0, hm⟩, 0, ?_⟩⟩
    intro hz
    have hnz : ‖(EuclideanSpace.basisFun (Fin m) ℝ) ⟨0, hm⟩‖ ≠ 0 := by
      rw [(EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.1 ⟨0, hm⟩]
      norm_num
    exact hnz (by rw [hz, norm_zero])
  have hbdd : (volume (Metric.closedBall (0 : EuBB m) 1) : ℝ≥0∞) ≠ ∞ := by
    exact (Bornology.IsBounded.measure_lt_top (Metric.isBounded_closedBall)).ne
  have hpos : 0 < (volume (Metric.closedBall (0 : EuBB m) 1) : ℝ≥0∞) := by
    simp
  exact ENNReal.toReal_pos hpos.ne' hbdd


/-- Product of finitely many real numbers all `≥ 1` is `≥ 1`. -/
private lemma prod_ge_one_of_ge_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  classical
  revert f
  refine Finset.induction_on s ?_ (fun a s has ih => ?_)
  · intro f hf
    simp
  · intro f hf
    rw [Finset.prod_insert has]
    have hfa : (1 : ℝ) ≤ f a := hf a (Finset.mem_insert_self a s)
    have hrest : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
      exact ih f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfa0 : 0 ≤ f a := le_trans zero_le_one hfa
    have hmain : f a * 1 ≤ f a * (∏ i ∈ s, f i) := mul_le_mul_of_nonneg_left hrest hfa0
    calc
      (1 : ℝ) ≤ f a := hfa
      _ = f a * 1 := by ring
      _ ≤ f a * (∏ i ∈ s, f i) := hmain

/-- Under the hypotheses `covolume = 1` and `λ₁ ≥ 1`, the top successive minimum is bounded
by `2^{2m}/vol(B₁)`. -/
lemma lambda_m_bound {m : ℕ} (hm : 0 < m) (L : Submodule ℤ (EuBB m)) [DiscreteTopology L]
    [IsZLattice ℝ L] (hcov : ZLattice.covolume L = 1)
    (hmin : ∀ v : L, v ≠ 0 → 1 ≤ ‖(v : EuBB m)‖) :
    Commons.Lattice.SuccessiveMinima.successiveMinimum L m ≤
      (2 : ℝ) ^ (2 * m) / (volume (Metric.closedBall (0 : EuBB m) 1)).toReal := by
  classical
  haveI : Nontrivial (EuBB m) := by
    refine ⟨⟨(EuclideanSpace.basisFun (Fin m) ℝ) ⟨0, hm⟩, 0, ?_⟩⟩
    intro hz
    have hnz : ‖(EuclideanSpace.basisFun (Fin m) ℝ) ⟨0, hm⟩‖ ≠ 0 := by
      rw [(EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.1 ⟨0, hm⟩]
      norm_num
    exact hnz (by rw [hz, norm_zero])
  let V : ℝ := (volume (Metric.closedBall (0 : EuBB m) 1)).toReal
  have hV : 0 < V := vol_unit_ball_pos hm
  have hprod := minkowski_second_upper (d := m) (hd := hm) (E := EuBB m) L (Commons.Lattice.Discrete.fullrank_finrank L inferInstance)
  have hprod' : (∏ i : Fin m, Commons.Lattice.SuccessiveMinima.successiveMinimum L (↑i + 1)) * V ≤
      (2 : ℝ) ^ (2 * m) := by
    simpa [hcov] using hprod
  have hlam_ge : ∀ i : Fin m, (1 : ℝ) ≤
      Commons.Lattice.SuccessiveMinima.successiveMinimum L (↑i + 1) := by
    intro i
    have hi_le : (i.val + 1) ≤ Module.finrank ℤ L := by
      rw [Commons.Lattice.Discrete.fullrank_finrank L inferInstance]
      omega
    exact Commons.Lattice.SuccessiveMinima.successiveMinimum_ge_of_forall_ne_zero_norm_ge L (1 : ℝ)
      (by omega)
      (Commons.Lattice.SuccessiveMinima.nonempty_successiveMinimumSet L (i.val + 1) hi_le) hmin
  have hlast : m - 1 < m := by omega
  let ilast : Fin m := ⟨m - 1, hlast⟩
  have hival : ilast.val + 1 = m := by
    simp [ilast]
    omega
  have hterm_le : Commons.Lattice.SuccessiveMinima.successiveMinimum L (↑ilast + 1) ≤
      ∏ i : Fin m, Commons.Lattice.SuccessiveMinima.successiveMinimum L (↑i + 1) := by
    have hsplit : (∏ i : Fin m, Commons.Lattice.SuccessiveMinima.successiveMinimum L (↑i + 1)) =
        Commons.Lattice.SuccessiveMinima.successiveMinimum L (↑ilast + 1) *
          ∏ i ∈ Finset.univ.erase ilast, Commons.Lattice.SuccessiveMinima.successiveMinimum L (↑i + 1) := by
      rw [← Finset.prod_erase_mul Finset.univ
        (fun i : Fin m => Commons.Lattice.SuccessiveMinima.successiveMinimum L (↑i + 1))
        (Finset.mem_univ ilast)]
      exact mul_comm _ _
    rw [hsplit]
    have hothers : (1 : ℝ) ≤ ∏ i ∈ Finset.univ.erase ilast,
        Commons.Lattice.SuccessiveMinima.successiveMinimum L (↑i + 1) := by
      exact prod_ge_one_of_ge_one (Finset.univ.erase ilast)
        (fun i : Fin m => Commons.Lattice.SuccessiveMinima.successiveMinimum L (↑i + 1)) (by
          intro i hi
          exact hlam_ge i)
    have hlam0 : 0 ≤ Commons.Lattice.SuccessiveMinima.successiveMinimum L (↑ilast + 1) :=
      le_trans (by norm_num : (0 : ℝ) ≤ 1) (hlam_ge ilast)
    nlinarith
  have hpr_ge : Commons.Lattice.SuccessiveMinima.successiveMinimum L m ≤
      ∏ i : Fin m, Commons.Lattice.SuccessiveMinima.successiveMinimum L (↑i + 1) := by
    have heq : Commons.Lattice.SuccessiveMinima.successiveMinimum L m =
        Commons.Lattice.SuccessiveMinima.successiveMinimum L (↑ilast + 1) := by
      exact (congrArg (Commons.Lattice.SuccessiveMinima.successiveMinimum L) hival).symm
    rw [heq]
    exact hterm_le
  have hmul : Commons.Lattice.SuccessiveMinima.successiveMinimum L m * V ≤ (2 : ℝ) ^ (2 * m) := by
    calc
      Commons.Lattice.SuccessiveMinima.successiveMinimum L m * V ≤
          (∏ i : Fin m, Commons.Lattice.SuccessiveMinima.successiveMinimum L (↑i + 1)) * V := by
        exact mul_le_mul_of_nonneg_right hpr_ge (le_of_lt hV)
      _ ≤ (2 : ℝ) ^ (2 * m) := hprod'
  exact (le_div_iff₀ hV).2 hmul

end BoundLambda

-- =====================================================================
-- Main theorem: a bounded basis for covolume-one lattices of minimum ≥ 1
-- =====================================================================

theorem bounded_basis_covolume_one :
    ∀ (m : ℕ), ∃ C : ℝ,
      ∀ (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology ℒ],
        IsZLattice ℝ ℒ → ZLattice.covolume ℒ = 1 →
        (∀ v : ℒ, v ≠ 0 → 1 ≤ ‖(v : EuclideanSpace ℝ (Fin m))‖) →
        ∃ b : Module.Basis (Fin m) ℤ ℒ,
          ∀ i : Fin m, ‖((b i : ℒ) : EuclideanSpace ℝ (Fin m))‖ ≤ C := by
  intro m
  by_cases hm0 : m = 0
  · -- m = 0 : the empty basis works, constant 0
    refine ⟨0, ?_⟩
    subst m
    intro ℒ hDT hℒ hcov hmin
    classical
    haveI : IsZLattice ℝ ℒ := hℒ
    have hfin : Module.finrank ℤ ℒ = 0 := by
      simpa using (Commons.Lattice.Discrete.fullrank_finrank ℒ inferInstance)
    let v : Fin 0 → ℒ := fun j => Fin.elim0 j
    have hv : LinearIndependent ℝ (fun j : Fin 0 => (v j : EuclideanSpace ℝ (Fin 0))) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      exact Fin.elim0 i
    obtain ⟨b, hb⟩ := bounded_basis_of_bounded_realizers ℒ hfin v hv 0 (by norm_num) (by
      intro j
      exact Fin.elim0 j)
    refine ⟨b, ?_⟩
    intro i
    simpa using (hb i)
  · -- m ≥ 1
    have hm : 0 < m := Nat.pos_of_ne_zero hm0
    let vol : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal
    let A : ℝ := (2 : ℝ) ^ (2 * m) / vol
    refine ⟨(2 * (m : ℝ) + 1) * A, ?_⟩
    intro ℒ hDT hℒ hcov hmin
    classical
    haveI : IsZLattice ℝ ℒ := hℒ
    have hfin : Module.finrank ℤ ℒ = m := Commons.Lattice.Discrete.fullrank_finrank ℒ inferInstance
    have hA0 : 0 ≤ A := by
      dsimp [A, vol]
      exact div_nonneg (pow_nonneg (by norm_num) _) (le_of_lt (vol_unit_ball_pos hm))
    have hA_lambda : Commons.Lattice.SuccessiveMinima.successiveMinimum ℒ m ≤ A := by
      dsimp [A, vol]
      exact lambda_m_bound hm ℒ hcov hmin
    obtain ⟨v, hv, hvl⟩ := Commons.Lattice.SuccessiveMinima.exact_realization
      (E := EuclideanSpace ℝ (Fin m)) ℒ m hfin
    have hvA : ∀ j : Fin m, ‖(v j : EuclideanSpace ℝ (Fin m))‖ ≤ A := by
      intro j
      have hmono : Commons.Lattice.SuccessiveMinima.successiveMinimum ℒ (j.val + 1) ≤
          Commons.Lattice.SuccessiveMinima.successiveMinimum ℒ m := by
        exact Commons.Lattice.SuccessiveMinima.successiveMinimum_mono ℒ (by omega)
          (by simp [hfin])
      exact le_trans (le_trans (hvl j) hmono) hA_lambda
    obtain ⟨b, hb⟩ := bounded_basis_of_bounded_realizers ℒ hfin v hv A hA0 hvA
    refine ⟨b, ?_⟩
    intro i
    exact hb i

end Commons.Lattice.Minkowski
