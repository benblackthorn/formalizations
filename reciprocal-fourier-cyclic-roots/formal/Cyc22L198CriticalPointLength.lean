module

public import Cyc22L198FixedGraphPointLength
public import Cyc22L198LocalizedFusion

import Cyc22L198PointStalkTransfer
import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

namespace RF.CyclicRootRoles.At22.Nearby
open MvPolynomial
noncomputable section

/-- The evaluation of the same moving graph point on its named principal open. -/
def fixedGraphOpenPointEval {h : Weight} {i : G} {m : Mark} (t : ℂ)
    (y : Option Slot → ℂ)
    (graph : graphClosure h i m ≤ RingHom.ker (eval (splitPoint t y)))
    (nonzero : eval (splitPoint t y) (gVar * position 0) ≠ 0) :
    FixedGraphOpen h i m t →ₐ[ℂ] ℂ := by
  let v := fixedGraphPointEval t y graph
  have hu : IsUnit (v (FixedGraphOpenWord h i m t)) :=
    isUnit_iff_ne_zero.mpr ((fixed_graph_point_eval_read t y graph _).symm ▸ nonzero)
  exact IsLocalization.Away.liftAlgHom (FixedGraphOpenWord h i m t) hu

theorem fixed_graph_open_point_read {h : Weight} {i : G} {m : Mark} (t : ℂ)
    (y : Option Slot → ℂ)
    (graph : graphClosure h i m ≤ RingHom.ker (eval (splitPoint t y)))
    (nonzero : eval (splitPoint t y) (gVar * position 0) ≠ 0)
    (f : FixedGraphRing h i m t) :
    fixedGraphOpenPointEval t y graph nonzero
      (algebraMap (FixedGraphRing h i m t) (FixedGraphOpen h i m t) f) =
      fixedGraphPointEval t y graph f := by
  simp only [fixedGraphOpenPointEval,
    IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

/-- Restrict the same fixed-mark transported point to the original
decone's critical algebra, with its separate inverse variables. -/
def movingCriticalFibreEval {h : Weight} {i : G} {m : Mark} (t : ℂ)
    (y : Option Slot → ℂ)
    (graph : graphClosure h i m ≤ RingHom.ker (eval (splitPoint t y)))
    (nonzero : eval (splitPoint t y) (gVar * position 0) ≠ 0)
    (ht : t ≠ 0) (bal : balanced (perturb h t)) (hw : ∀ j, perturb h t j ≠ 0) :
    Fibre (perturb h t) →ₐ[ℂ] ℂ :=
  ((fixedGraphOpenPointEval t y graph nonzero).comp
    (fixedMarkLocalizedAlgEquiv h i m t ht bal hw).symm.toAlgHom).comp
      (IsScalarTower.toAlgHom ℂ (Fibre (perturb h t)) (CriticalOverlap (perturb h t) i))

/-- The stalk is at the normalized original moving position, not merely
at an unnamed point of an isomorphic overlap. -/
theorem moving_critical_fibre_eval_position {h : Weight} {i : G} {m : Mark} (t : ℂ)
    (y : Option Slot → ℂ)
    (graph : graphClosure h i m ≤ RingHom.ker (eval (splitPoint t y)))
    (nonzero : eval (splitPoint t y) (gVar * position 0) ≠ 0)
    (ht : t ≠ 0) (bal : balanced (perturb h t)) (hw : ∀ j, perturb h t j ≠ 0)
    (j : G) :
    movingCriticalFibreEval t y graph nonzero ht bal hw
      (Ideal.Quotient.mk (criticalIdeal (perturb h t)) (xVar j)) =
        (y (some (.inl 0)))⁻¹ * y (some (.inl j)) := by
  let g := fixedGraphOpenPointEval t y graph nonzero
  have read (k : G) :
      (fixedGraphTestHom h i m t g).val (position k) = y (some (.inl k)) := by
    rw [fixedGraphTestHom_read]
    change fixedGraphOpenPointEval t y graph nonzero
      (algebraMap (FixedGraphRing h i m t) (FixedGraphOpen h i m t)
        (Ideal.Quotient.mk (FixedGraphIdeal h i m t) (position k))) = _
    rw [fixed_graph_open_point_read, fixed_graph_point_eval_read, position, eval_X]; rfl
  have eq := fixedMarkLocalizedAlgEquiv_position h i m t ht bal hw g j
  rw [criticalOverlapTestHom_read, read 0, read j, Ring.inverse_eq_inv] at eq
  exact eq

/-- The inverse coordinates are the actual reciprocals of the forms at the
same normalized position, so the whole evaluation point is identified. -/
theorem moving_critical_fibre_eval_inverse {h : Weight} {i : G} {m : Mark} (t : ℂ)
    (y : Option Slot → ℂ)
    (graph : graphClosure h i m ≤ RingHom.ker (eval (splitPoint t y)))
    (nonzero : eval (splitPoint t y) (gVar * position 0) ≠ 0)
    (ht : t ≠ 0) (bal : balanced (perturb h t)) (hw : ∀ j, perturb h t j ≠ 0)
    (j : Mark) :
    movingCriticalFibreEval t y graph nonzero ht bal hw
      (Ideal.Quotient.mk (criticalIdeal (perturb h t)) (inverseVar j)) =
        (form j (fun k => (y (some (.inl 0)))⁻¹ * y (some (.inl k))))⁻¹ := by
  let w := perturb h t
  let x (k : G) := (y (some (.inl 0)))⁻¹ * y (some (.inl k))
  let u := movingCriticalFibreEval t y graph nonzero ht bal hw
  let a : Chart →ₐ[ℂ] ℂ := u.comp (Ideal.Quotient.mkₐ ℂ (criticalIdeal w))
  have at_x (k : G) : a (xVar k) = x k :=
    moving_critical_fibre_eval_position t y graph nonzero ht bal hw k
  have at_form : a (chartForm j) = form j x := by
    simp only [chartForm, form, map_sum, map_mul, MvPolynomial.C_eq_algebraMap,
      AlgHom.commutes, at_x, show algebraMap ℂ ℂ = RingHom.id ℂ by rfl, RingHom.id_apply]
  have inJ : chartForm j * inverseVar j - 1 ∈ criticalIdeal w :=
    Ideal.subset_span (Or.inr (Or.inl ⟨j, rfl⟩))
  have killed : a (chartForm j * inverseVar j - 1) = 0 := by
    change u (Ideal.Quotient.mk (criticalIdeal w) (chartForm j * inverseVar j - 1)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr inJ, map_zero]
  have unit : form j x * a (inverseVar j) = 1 :=
    sub_eq_zero.mp (by simpa only [map_sub, map_mul, map_one, at_form] using killed)
  have nz : form j x ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at unit
    exact zero_ne_one unit
  change a (inverseVar j) = (form j x)⁻¹
  exact mul_left_cancel₀ nz (unit.trans (mul_inv_cancel₀ nz).symm)

/-- Localizing at this same moving point on either principal overlap
does not change its stalk. Hence the original critical stalk itself,
rather than its reduced quotient or residue field, is scalar. -/
def movingCriticalPointScalar {h : Weight} {i : G} {m : Mark} (t : ℂ)
    (y : Option Slot → ℂ) (F : Option Slot → Ambient)
    (graph : graphClosure h i m ≤ RingHom.ker (eval (splitPoint t y)))
    (sub : ∀ j, F j ∈ graphClosure h i m)
    (det : (Matrix.det (fun j k => eval y (pderiv k (verticalSpecialize t (F j)))) : ℂ) ≠ 0)
    (nonzero : eval (splitPoint t y) (gVar * position 0) ≠ 0)
    (ht : t ≠ 0) (bal : balanced (perturb h t)) (hw : ∀ j, perturb h t j ≠ 0) :
    let v := movingCriticalFibreEval t y graph nonzero ht bal hw
    let p := RingHom.ker v.toRingHom
    letI : p.IsPrime := RingHom.ker_isPrime v.toRingHom
    Localization.AtPrime p ≃ₐ[ℂ] ℂ := by
  let vG := fixedGraphPointEval t y graph
  let vG' := fixedGraphOpenPointEval t y graph nonzero
  let E := fixedMarkLocalizedAlgEquiv h i m t ht bal hw
  let vC' := vG'.comp E.symm.toAlgHom
  let vC := movingCriticalFibreEval t y graph nonzero ht bal hw
  let pG := RingHom.ker vG.toRingHom
  let pG' := RingHom.ker vG'.toRingHom
  let pC' := RingHom.ker vC'.toRingHom
  let pC := RingHom.ker vC.toRingHom
  letI : pG.IsPrime := RingHom.ker_isPrime vG.toRingHom
  letI : pG'.IsPrime := RingHom.ker_isPrime vG'.toRingHom
  letI : pC'.IsPrime := RingHom.ker_isPrime vC'.toRingHom
  letI : pC.IsPrime := RingHom.ker_isPrime vC.toRingHom
  have Gpull : pG = pG'.comap (algebraMap (FixedGraphRing h i m t) (FixedGraphOpen h i m t)) := by
    ext f
    change vG f = 0 ↔ vG' (algebraMap (FixedGraphRing h i m t) (FixedGraphOpen h i m t) f) = 0
    rw [fixed_graph_open_point_read]
  have Epull : pG' = pC'.comap E.toRingHom := by
    ext f
    change vG' f = 0 ↔ vG' (E.symm (E f)) = 0
    rw [E.symm_apply_apply]
  have Cpull : pC = pC'.comap
      (algebraMap (Fibre (perturb h t)) (CriticalOverlap (perturb h t) i)) := by
    ext f
    rfl
  have EG : Localization.AtPrime pG ≃ₐ[ℂ] Localization.AtPrime pG' := by
    have aux (p : Ideal (FixedGraphRing h i m t)) [p.IsPrime]
        (eq : p = pG'.comap (algebraMap (FixedGraphRing h i m t) (FixedGraphOpen h i m t))) :
        Localization.AtPrime p ≃ₐ[ℂ] Localization.AtPrime pG' := by
      subst p
      exact principalPointStalkEquiv (FixedGraphOpenWord h i m t) vG'
    exact aux _ Gpull
  have EC : Localization.AtPrime pC ≃ₐ[ℂ] Localization.AtPrime pC' := by
    have aux (p : Ideal (Fibre (perturb h t))) [p.IsPrime]
        (eq : p = pC'.comap (algebraMap (Fibre (perturb h t)) (CriticalOverlap (perturb h t) i))) :
        Localization.AtPrime p ≃ₐ[ℂ] Localization.AtPrime pC' := by
      subst p
      exact principalPointStalkEquiv (CriticalOverlapWord (perturb h t) i) vC'
    exact aux _ Cpull
  let EM := Localization.localAlgEquiv pG' pC' E Epull
  exact EC.trans (EM.symm.trans (EG.symm.trans
    (fixedGraphPointStalkScalar t y F graph sub det)))

end
end RF.CyclicRootRoles.At22.Nearby
