module

public import Cyc22L198NearbyPolynomialDeterminant
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Cyc22L198NearbyCotangentMatrix
import Cyc22L198NearbyLocalContraction
import Cyc22L198NearbyTaylor
import Mathlib.RingTheory.Finiteness.Basic

public section

namespace RF.CyclicRootRoles.At22.Nearby
open MvPolynomial Filter
open scoped BigOperators Topology

/-- A zero of the actual square polynomial rows with nonsingular Jacobian
has the scalar field as its full polynomial point algebra. -/
noncomputable def polynomialRowsLocalEquiv {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : σ → MvPolynomial σ ℂ) (x : σ → ℂ)
    [(RingHom.ker (eval x)).IsPrime]
    (zero : ∀ j, eval x (F j) = 0)
    (det : (Matrix.det (fun j k => eval x (pderiv k (F j))) : ℂ) ≠ 0) :
    let S := Localization.AtPrime (RingHom.ker (eval x))
    (S ⧸ Ideal.span (Set.range (fun j => algebraMap (MvPolynomial σ ℂ) S (F j)))) ≃ₐ[ℂ] ℂ := by
  let B := MvPolynomial σ ℂ
  let p : Ideal B := RingHom.ker (eval x)
  let S := Localization.AtPrime p
  let a := algebraMap B S
  let D (j : σ) : B := X j - C (x j)
  let J : Ideal B := Ideal.span (Set.range F)
  let Q := J ⊔ p ^ 2
  let q := Ideal.Quotient.mk Q
  let M : Matrix σ σ ℂ := fun j k => eval x (pderiv k (F j))
  have hJ : J ≤ p := Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact zero j)
  have hrow (j : σ) : q (F j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩))
  have hlinear (j : σ) : (∑ k, algebraMap ℂ (B ⧸ Q) (M j k) * q (D k)) = 0 := by
    have h := point_taylor_mod x J (F j)
    change q (F j) = q (C (eval x (F j))) +
      ∑ k, q (C (eval x (pderiv k (F j)))) * q (D k) at h
    rw [hrow j, zero j, map_zero, map_zero, zero_add] at h
    exact h.symm
  have hclasses : (fun j => q (D j)) = 0 :=
    derivative_coefficients_zero M det (fun j => q (D j)) hlinear
  have Dp (j : σ) : D j ∈ p := by
    change eval x (X j - C (x j)) = 0
    simp
  have pgen : p = Ideal.span (Set.range D) := by
    let L : Ideal B := Ideal.span (Set.range D)
    let b := Ideal.Quotient.mk L
    have same : b = b.comp ((C : ℂ →+* B).comp (eval x)) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, eval_C]
      intro j
      have test : b (D j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
      simpa only [D, RingHom.comp_apply, eval_X, map_sub, sub_eq_zero] using test
    apply le_antisymm
    · intro f hf
      have hz : eval x f = 0 := hf
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have h := DFunLike.congr_fun same f
      simpa only [RingHom.comp_apply, hz, map_zero] using h
    · exact Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Dp j)
  have hfg : p.FG := by
    rw [pgen]
    exact Submodule.fg_span (Set.finite_range D)
  have hcot : p ≤ Q := pgen.le.trans (Ideal.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hclasses j)))
  have hm : J.map a = IsLocalRing.maximalIdeal S :=
    local_rows_eq_maximal hfg hJ hcot
  have hrows : J.map a = Ideal.span (Set.range (fun j => a (F j))) := by
    change (Ideal.span (Set.range F)).map a = _
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  exact localQuotientEquivEvaluation (aeval x) (p := p) rfl (hrows.symm.trans hm)

end RF.CyclicRootRoles.At22.Nearby
