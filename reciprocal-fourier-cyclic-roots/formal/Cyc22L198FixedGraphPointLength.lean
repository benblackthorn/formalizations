module

public import Cyc22L198LocalizedPresentation
public import Cyc22L198NearbyPolynomialDeterminant

import Cyc22L198NearbyPolynomialQuotient
public import Cyc22L198PointStalkTransfer

public section

namespace RF.CyclicRootRoles.At22.Nearby
open MvPolynomial
noncomputable section

/-- Reinsert the spatial variables in the fixed original graph fibre. -/
def fixedGraphSpatial (h : Weight) (i : G) (m : Mark) (t : ℂ) :
    MvPolynomial (Option Slot) ℂ →ₐ[ℂ] FixedGraphRing h i m t :=
  (Ideal.Quotient.mkₐ ℂ (FixedGraphIdeal h i m t)).comp
    (rename (fun j : Option Slot => (some j : MovingSlot)))

theorem fixed_graph_spatial_specialize (h : Weight) (i : G) (m : Mark) (t : ℂ)
    (P : Ambient) :
    fixedGraphSpatial h i m t (verticalSpecialize t P) =
      Ideal.Quotient.mk (FixedGraphIdeal h i m t) P := by
  let q := Ideal.Quotient.mkₐ ℂ (FixedGraphIdeal h i m t)
  have et : q epsVar = q (C t) := by
    have hx : epsVar - C t ∈ FixedGraphIdeal h i m t :=
      Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
    have hz : q (epsVar - C t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    exact sub_eq_zero.mp (by simpa only [map_sub] using hz)
  have E : (fixedGraphSpatial h i m t).comp (verticalSpecialize t) = q := by
    apply MvPolynomial.algHom_ext
    intro j
    cases j with
    | none =>
        change q (rename (fun j : Option Slot => (some j : MovingSlot))
          (verticalSpecialize t (X none))) = q epsVar
        rw [verticalSpecialize, aeval_X, rename_C]
        exact et.symm
    | some j =>
        simp only [fixedGraphSpatial, AlgHom.comp_apply, verticalSpecialize,
          aeval_X, rename_X, q]
  exact DFunLike.congr_fun E P

theorem fixed_graph_spatial_surjective (h : Weight) (i : G) (m : Mark) (t : ℂ) :
    Function.Surjective (fixedGraphSpatial h i m t) := by
  intro u
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  exact ⟨verticalSpecialize t f, fixed_graph_spatial_specialize h i m t f⟩

/-- Evaluate the actual fixed graph quotient at the chosen moving point. -/
def fixedGraphPointEval {h : Weight} {i : G} {m : Mark} (t : ℂ)
    (y : Option Slot → ℂ)
    (graph : graphClosure h i m ≤ RingHom.ker (eval (splitPoint t y))) :
    FixedGraphRing h i m t →ₐ[ℂ] ℂ := by
  have hkill : FixedGraphIdeal h i m t ≤
      RingHom.ker (aeval (splitPoint t y)).toRingHom := by
    apply sup_le
    · exact graph
    · apply Ideal.span_le.mpr
      intro P hP
      obtain rfl := Set.mem_singleton_iff.mp hP
      change aeval (splitPoint t y) (epsVar - C t) = 0
      simp [epsVar, splitPoint]
  exact Ideal.Quotient.liftₐ _ (aeval (splitPoint t y)) fun f hf => hkill hf

theorem fixed_graph_point_eval_read {h : Weight} {i : G} {m : Mark} (t : ℂ)
    (y : Option Slot → ℂ)
    (graph : graphClosure h i m ≤ RingHom.ker (eval (splitPoint t y))) (P : Ambient) :
    fixedGraphPointEval t y graph (Ideal.Quotient.mk (FixedGraphIdeal h i m t) P) =
      eval (splitPoint t y) P := by
  rfl

/-- The same square rows, with the literal parameter specialized, force
the full fixed graph stalk at the same moving point to be scalar. -/
def fixedGraphPointStalkScalar {h : Weight} {i : G} {m : Mark} (t : ℂ)
    (y : Option Slot → ℂ) (F : Option Slot → Ambient)
    (graph : graphClosure h i m ≤ RingHom.ker (eval (splitPoint t y)))
    (sub : ∀ j, F j ∈ graphClosure h i m)
    (det : (Matrix.det (fun j k => eval y (pderiv k (verticalSpecialize t (F j)))) : ℂ) ≠ 0) :
    let v := fixedGraphPointEval t y graph
    let q := RingHom.ker v.toRingHom
    letI : q.IsPrime := RingHom.ker_isPrime v.toRingHom
    Localization.AtPrime q ≃ₐ[ℂ] ℂ := by
  let B := MvPolynomial (Option Slot) ℂ
  let p : Ideal B := RingHom.ker (eval y)
  letI : p.IsPrime := RingHom.ker_isPrime (eval y)
  let S := Localization.AtPrime p
  let G (j : Option Slot) := verticalSpecialize t (F j)
  let J : Ideal B := Ideal.span (Set.range G)
  let f := fixedGraphSpatial h i m t
  let v := fixedGraphPointEval t y graph
  have zeros (j : Option Slot) : eval y (G j) = 0 :=
    (vertical_specialize_eval t y (F j)).trans (graph (sub j))
  have hrows : J.map (algebraMap B S) =
      Ideal.span (Set.range (fun j => algebraMap B S (G j))) := by
    change (Ideal.span (Set.range G)).map (algebraMap B S) = _
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  let square : (S ⧸ J.map (algebraMap B S)) ≃ₐ[ℂ] ℂ :=
    (Ideal.quotientEquivAlgOfEq ℂ hrows).trans (polynomialRowsLocalEquiv G y zeros det)
  have comp : v.comp f = aeval y := by
    apply MvPolynomial.algHom_ext
    intro j
    have qx : f (X j) = Ideal.Quotient.mk (FixedGraphIdeal h i m t) (X (.some j)) := by
      simp only [f, fixedGraphSpatial, AlgHom.comp_apply, rename_X, Ideal.Quotient.mkₐ_eq_mk]
    rw [AlgHom.comp_apply, qx, fixed_graph_point_eval_read, eval_X, aeval_X]; rfl
  have kill : J ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change fixedGraphSpatial h i m t (verticalSpecialize t (F j)) = 0
    rw [fixed_graph_spatial_specialize, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left (sub j)
  exact receivingStalkScalar f (fixed_graph_spatial_surjective h i m t) v
    (aeval y) comp (p := p) rfl J kill square

end
end RF.CyclicRootRoles.At22.Nearby
