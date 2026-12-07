/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.PenalizedMaximizer.PenalizedMaximizerCoordinates
import HadamardCount.LatticePoints.PenalizedMaximizer.PenalizedMaximizerCovariance

/-!
# The covariance bound on the span of a maximizer

The penalized weights vanish outside the span of `B`, so the sums over the lattice at a
maximizer `B` are sums over the lattice points in that span. In the coordinates of
`familyWhitener B`, the covariance bound at the maximizer says that the Gaussian of precision
`π` on those points has second moment in direction `familyWhitener B u` at least
`2s²‖u‖²` times its mass.
-/

public section

noncomputable section
open Set Module
open scoped InnerProductSpace BigOperators
namespace HadamardCount.LatticePoints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n k d : ℕ}

/-- Reindex a sum onto an injective enumeration of its supporting subset. -/
theorem tsum_comp_eq_of_range_inter {A H X : Type*} (u : A→X) (v : H→X)
    (hu : Function.Injective u)
    (hv : Function.Injective v) (S : Set X) (hrange : Set.range v = Set.range u ∩ S)
    (f : X→ℝ) (h0 : ∀x, x∉S → f x=0) : (∑' i, f (u i)) = ∑' j, f (v j) := by
  classical
  have hinc (j:H) : ∃i:A, u i=v j := (hrange ▸ Set.mem_range_self j).1
  choose h hh using hinc
  have hinj : Function.Injective h := by
    intro a b he
    exact hv ((hh a).symm.trans ((congrArg u he).trans (hh b)))
  have hs : Function.support (fun i => f (u i)) ⊆ Set.range h := by
    intro i hi
    have huS : u i∈S := by
      by_contra hn
      exact hi (h0 _ hn)
    obtain ⟨j,hj⟩ := (show u i ∈ Set.range v from hrange.symm ▸ ⟨Set.mem_range_self i,
      huS⟩)
    exact ⟨j,hu ((hh j).trans hj)⟩
  calc
    _ = ∑' j, f (u (h j)) := (hinj.tsum_eq hs).symm
    _ = _ := tsum_congr fun j => congrArg f (hh j)

/-- The map from coordinates in any real basis `v` of the span of `B` to the coordinates
given by `familyWhitener B`. -/
@[expose]
def whitenedSubspaceBasis (B : Fin d → E) (v : Basis (Fin k) ℝ (familySpan B)) :
    (Fin k → ℝ) ≃L[ℝ] LinearMap.range (familyCoeffs B) :=
  v.equivFunL.symm.trans (familyWhitener B)

/-- The covariance bound at a maximizer, restricted to the span of `B`. Let `B` maximize
the trace-penalized Gaussian mass at `s`, and let `v` be a basis of the lattice points in
the span of `B`. In the coordinates of `familyWhitener B`, the Gaussian of precision `π` on
the lattice spanned by `v` has second moment in direction `familyWhitener B u` at least
`2s²‖u‖²` times its mass. -/
theorem maximizer_span_second_ge (b : Basis (Fin n) ℝ E) {s : ℝ} (hs : 0<s)
    (B : Fin d → E)
    (hbest : ∀ C : Fin d → E, penalizedGaussianMass b.equivFunL.symm s C ≤
      penalizedGaussianMass b.equivFunL.symm s B)
    (v : Basis (Fin k) ℝ (familySpan B))
    (hblock : Set.range (fun z => ((basisIntegerMap v.equivFunL.symm z : familySpan B):E)) =
      Set.range (basisIntegerMap b.equivFunL.symm) ∩ (familySpan B : Set E))
    (u : familySpan B) :
    (2*s^2*‖u‖^2) * basisGaussianMass (whitenedSubspaceBasis B v) Real.pi 0 ≤
      ∑' z, Real.exp (-Real.pi*‖basisIntegerMap (whitenedSubspaceBasis B v) z‖^2)*
        ⟪basisIntegerMap (whitenedSubspaceBasis B v) z,familyWhitener B u⟫_ℝ^2 := by
  let X := basisIntegerMap b.equivFunL.symm
  let Z := basisIntegerMap v.equivFunL.symm
  let T := whitenedSubspaceBasis B v
  let Y := basisIntegerMap T
  let P := Real.exp (-2*Real.pi*s^2*familyTrace B)
  let y := (familyOperatorOnSpanEquiv B).symm u
  have hP : 0<P := Real.exp_pos _
  have hY (j) : Y j = familyWhitener B (Z j) := rfl
  have heval (j) : penalizedWeight s B (Z j:E) = P*Real.exp (-Real.pi*‖Y j‖^2) := by
    rw [hY,penalizedWeight_eq_whitened]
  have hoff (x:E) (hx : x ∉ familySpan B) : penalizedWeight s B x=0 :=
    le_antisymm (not_lt.mp fun hp => hx (mem_familySpan_of_penalizedWeight_pos B hp))
      (penalizedWeight_nonneg _ _ _)
  have hres (f:E→ℝ) (hf : ∀x, x∉familySpan B → f x=0) :
      (∑' z, f (X z)) = ∑' j, f (Z j:E) := tsum_comp_eq_of_range_inter X (fun j => (Z j:E))
    (basisIntegerMap_injective _)
      (Subtype.val_injective.comp (basisIntegerMap_injective _)) _ hblock f hf
  have hm : penalizedGaussianMass b.equivFunL.symm s B = P*basisGaussianMass T Real.pi 0 := by
    change (∑' z,penalizedWeight s B (X z)) = _
    rw [hres _ hoff]
    simp only [heval,tsum_mul_left,basisGaussianMass,add_zero]
    rfl
  have hm2 : (∑'z,penalizedWeight s B (X z)*⟪X z,(y:E)⟫_ℝ^2) =
      P*(∑'j,Real.exp (-Real.pi*‖Y j‖^2)*⟪Y j,familyWhitener B u⟫_ℝ^2) := by
    rw [hres (fun x => penalizedWeight s B x * ⟪x,(y:E)⟫_ℝ^2)
      (fun x hx => by rw [hoff x hx,zero_mul]),←tsum_mul_left]
    apply tsum_congr
    intro j
    rw [heval,hY,familyWhitener_inner]
    ring
  have H := maximizer_centered_second_ge b.equivFunL.symm hs B hbest (y:E)
  rw [familyOperatorOnSpanEquiv_symm_apply,hm] at H
  change 2*s^2*‖u‖^2*(P*basisGaussianMass T Real.pi 0) ≤
    ∑'z,penalizedWeight s B (X z)*⟪X z,(y:E)⟫_ℝ^2 at H
  rw [hm2] at H
  apply le_of_mul_le_mul_left _ hP
  have heq : P*(2*s^2*‖u‖^2*basisGaussianMass T Real.pi 0) =
      2*s^2*‖u‖^2*(P*basisGaussianMass T Real.pi 0) := by ring
  rw [heq]
  exact H

end HadamardCount.LatticePoints
