module

public import Cyc22L198NearbyImplicit
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Cyc22L198NearbyRows
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Constructions

public section

namespace RF.CyclicRootRoles.At22.Nearby
open MvPolynomial Filter
open scoped Topology
noncomputable section

/-- Specialize the literal parameter, keeping every vertical variable. -/
@[expose] def verticalSpecialize (t : ℂ) : Ambient →ₐ[ℂ] MvPolynomial (Option Slot) ℂ :=
  aeval (fun j => match j with
    | none => C t
    | some k => X k)

/-- Partial derivatives in the spatial variables commute with fixing t. -/
theorem vertical_specialize_pderiv (t : ℂ) (k : Option Slot) (p : Ambient) :
    verticalSpecialize t (pderiv (.some k) p) = pderiv k (verticalSpecialize t p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp [verticalSpecialize]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [pderiv_mul, map_add, map_mul, hp]
    cases j with
    | none =>
      have n : (none : MovingSlot) ≠ .some k := by simp
      simp [verticalSpecialize, pderiv_X_of_ne n]
    | some j =>
      by_cases e : j = k
      · subst j
        simp [verticalSpecialize]
      · have nn : (some j : MovingSlot) ≠ some k := fun a => e (Option.some.inj a)
        simp [verticalSpecialize, pderiv_X_of_ne e, pderiv_X_of_ne nn]

theorem vertical_specialize_eval (t : ℂ) (y : Option Slot → ℂ) (p : Ambient) :
    eval y (verticalSpecialize t p) = eval (splitPoint t y) p := by
  have maps : (eval y).comp (verticalSpecialize t).toRingHom =
      eval (splitPoint t y) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [verticalSpecialize, RingHom.comp_apply]
    intro j
    cases j <;> simp [verticalSpecialize, splitPoint, RingHom.comp_apply]
  exact DFunLike.congr_fun maps p

/-- The vertical polynomial Jacobian of the same chosen rows stays
    invertible after specializing any sufficiently nearby parameter. -/
theorem nearby_vertical_determinant (z : Pair) (s b : Option Slot → Ambient)
    (hs : ∀ j, eval (evaluateAt z) (s j) ≠ 0) :
    let p : Option Slot → ℂ := fun j => evaluateAt z (.some j)
    let F : Option Slot → Ambient := fun j =>
      s j * (X (.some j) - C (p j)) - epsVar * b j
    ∀ᶠ v : ℂ × (Option Slot → ℂ) in 𝓝 ((0 : ℂ), p),
      Matrix.det (Matrix.of fun j k => eval v.2 (pderiv k (verticalSpecialize v.1 (F j)))) ≠ 0 := by
  classical
  let p : Option Slot → ℂ := fun j => evaluateAt z (.some j)
  let F (j : Option Slot) := s j * (X (.some j) - C (p j)) - epsVar * b j
  let J : Matrix (Option Slot) (Option Slot) Ambient := fun j k => pderiv (.some k) (F j)
  let e := eval (evaluateAt z)
  have middle : e.mapMatrix J = Matrix.diagonal (fun j => e (s j)) := by
    apply Matrix.ext
    intro j k
    rw [Matrix.diagonal_apply]
    change eval (evaluateAt z) (pderiv (.some k) (F j)) = _
    simpa only [F, p, Option.some.injEq] using
      cleared_coordinate_pderiv z (.some j) (.some k) (by simp) (s j) (b j)
  have e0 : eval (evaluateAt z) J.det ≠ 0 := by
    change e J.det ≠ 0
    rw [RingHom.map_det, middle, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hs j)
  let lift (v : ℂ × (Option Slot → ℂ)) := splitPoint v.1 v.2
  have lc : Continuous lift := by
    apply continuous_pi
    intro k
    cases k with
    | none => exact continuous_fst
    | some j => exact (continuous_apply j).comp continuous_snd
  have c0 : lift (0, p) = evaluateAt z := by
    funext j
    cases j <;> rfl
  have lt : Tendsto lift (𝓝 ((0 : ℂ), p)) (𝓝 (evaluateAt z)) := by
    rw [← c0]
    exact lc.continuousAt
  have dc : ContinuousAt (fun y => eval y J.det) (evaluateAt z) :=
    (AnalyticOnNhd.eval_mvPolynomial J.det _ (Set.mem_univ _)).continuousAt
  refine (lt.eventually (dc.eventually_ne e0)).mono fun v hv => ?_
  change eval (splitPoint v.1 v.2) J.det ≠ 0 at hv
  rw [RingHom.map_det] at hv
  have eq : (fun j k => eval v.2 (pderiv k (verticalSpecialize v.1 (F j))) :
        Matrix (Option Slot) (Option Slot) ℂ) = (eval (splitPoint v.1 v.2)).mapMatrix J := by
    apply Matrix.ext
    intro j k
    change eval v.2 (pderiv k (verticalSpecialize v.1 (F j))) =
      eval (splitPoint v.1 v.2) (pderiv (.some k) (F j))
    rw [← vertical_specialize_pderiv, vertical_specialize_eval]
  rwa [eq]

end
end RF.CyclicRootRoles.At22.Nearby
