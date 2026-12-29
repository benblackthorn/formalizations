module

public import Cyc22L198ArchivedStatement
import Cyc22L198ArchivedPhysical
import Cyc22L198NearbyAnchoredStationary
import Cyc22L198NearbyFixedBall
import Cyc22L198NearbyPolynomialDeterminant
import Cyc22L198CutDirection
import Cyc22EraseLiveThreeEntire
import Cyc22L198CriticalPointLength
import Cyc22L198ArchiveClearedRows

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.Nearby
open MvPolynomial Filter
open scoped BigOperators Topology
open RFPalomar.Boundary (cyclicArrangement)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveBridge (radial_all)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread.Compare
noncomputable section
attribute [local irreducible] labels RFPalomar.Boundary.balancedFlats

/-- Every actual archived balanced circuit has its unique nearby
    normalized pole-free branch and the original unreduced local length. -/
theorem archived_simple_boundary_loss (R : Finset (Fin 22 ⊕ Fin 22))
    (member : R ∈ (cyclicArrangement 22).balancedFlats) :
    (cyclicArrangement 22).HasOneSimpleBoundaryLoss R := by
  classical
  let D := cyclicArrangement 22
  let r := Literal.originalMask R
  have hr : r ∈ labels := (Literal.archived_flat_readback R).mp member
  have readLabel (j : Mark) : selected r j ↔ j ∈ R := by
    have e : Literal.originalMark j = j := by cases j <;> rfl
    have hj := Literal.original_selected R j
    erw [e] at hj
    exact hj
  have readForm (j : Fin 22 ⊕ Fin 22) (v : Fin 22 → ℂ) : D.form j v = form j v := by
    change (cyclicArrangement 22).form j v = form j v
    erw [Literal.archived_form, Literal.flatForm_apply]
  have readWeight (t : ℂ) : (D.perturb t).weight = perturb Audit.anchorWeight t := by
    funext j
    simp only [RFPalomar.Boundary.perturb, D, cyclicArrangement, perturb,
      central, Audit.anchorWeight]
    split <;> split <;> first | rfl | contradiction | (rw [Nat.cast_zero]; rfl)
  have stationary (t : ℂ) (v : Vec) :
      (D.perturb t).PoleFreeStationary v ↔
        (∀ j, form j v ≠ 0) ∧
          dependence (fun j => perturb Audit.anchorWeight t j / form j v) := by
    have same : (D.perturb t).form = D.form := rfl
    unfold RFPalomar.Boundary.PoleFreeStationary
    rw [same, readWeight]
    have vf (j : Fin 22 ⊕ Fin 22) : D.form j v = form j v := readForm j v
    simp only [vf, readForm, dependence_iff_stationary]
    exact Iff.rfl
  have axisRead (t : ℂ) (j : Mark) (k : G) :
      (D.perturb t).form j (RFPalomar.Boundary.axis k) = coefficient j k := by
    change D.form j (RFPalomar.Boundary.axis k) = coefficient j k
    erw [readForm j (RFPalomar.Boundary.axis k), form, Finset.sum_eq_single k]
    · unfold RFPalomar.Boundary.axis
      erw [Legendre.Kary.Signed.Laurent.FourierNewton.coordinateVector_same, mul_one]
    · intro a _ ha
      unfold RFPalomar.Boundary.axis
      erw [Legendre.Kary.Signed.Laurent.FourierNewton.coordinateVector_of_ne ha, mul_zero]
    · exact fun h => (h (Finset.mem_univ k)).elim
  obtain ⟨i, m, z, point, rd, one⟩ := anchor_chart_exists (radial_all CompareAtlas.primitive) hr
  obtain ⟨s, b, ψ, ρ, hs, hi, ψ0, lim, ρpos, x0, xlim, close⟩ :=
    nearby_chart_in_fixed_ball hr point rd one anchor_charged
  let p : Option Slot → ℂ := fun j => evaluateAt z (.some j)
  let F : Option Slot → Ambient := fun j =>
    s j * (X (.some j) - C (p j)) - epsVar * b j
  let x : ℂ → Vec := fun t j => ψ t (.some (.inl j))
  have dt : ∀ᶠ t in 𝓝 (0 : ℂ),
      (Matrix.det (fun j k => eval (ψ t) (pderiv k (verticalSpecialize t (F j)))) :
        ℂ) ≠ 0 := by
    have into : Tendsto (fun t : ℂ => (t, ψ t)) (𝓝 0) (𝓝 ((0 : ℂ), p)) :=
      tendsto_id.prodMk_nhds lim
    exact into.eventually (nearby_vertical_determinant z s b hs)
  have bal (t : ℂ) : balanced (perturb Audit.anchorWeight t) := by
    have b₀ : (∑ j : Mark, central j) = 0 := Literal.central_total
    have b₁ : (∑ j : Mark, Audit.anchorWeight j) = 0 := anchor_charged.1
    change (∑ j : Mark, (central j + t * Audit.anchorWeight j)) = 0
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, b₀, b₁, mul_zero, add_zero]
  change D.HasOneSimpleBoundaryLoss R
  unfold RFPalomar.Boundary.HasOneSimpleBoundaryLoss
  refine ⟨i, z.1, point.1, ?_, ρ, x, ρpos, x0, xlim, ?_⟩
  · intro j
    erw [readForm j z.1]
    exact (rd.1 j).trans (readLabel j)
  refine (close.and dt).mono fun t ⟨hc, hd⟩ ht => ?_
  obtain ⟨graph, hg, hw, pin, ball, pole, stat, unique, anchor⟩ := hc ht
  have graphEval : graphClosure Audit.anchorWeight i m ≤ RingHom.ker (eval (splitPoint t (ψ t))) :=
    fun f hf => RingHom.mem_ker.mpr (graph f hf)
  have hu : eval (splitPoint t (ψ t)) (gVar * position 0) ≠ 0 := by
    simpa only [map_mul, eval_X, gVar, position, splitPoint, x] using mul_ne_zero hg anchor
  refine ⟨pin, ball, (stationary t _).mpr ⟨pole, stat⟩, ?_, anchor, ?_⟩
  · intro v near hv vStat
    obtain ⟨vPole, vStation⟩ := (stationary t v).mp vStat
    exact unique v near hv vPole vStation
  let u : Vec := fun k => (x t 0)⁻¹ * x t k
  have u0 : u 0 = 1 := inv_mul_cancel₀ anchor
  have scaleForm (j : Mark) : form j u = (x t 0)⁻¹ * form j (x t) :=
    Literal.form_scale _ _ _
  have uPole (j : Mark) : form j u ≠ 0 := by
    rw [scaleForm]
    exact mul_ne_zero (inv_ne_zero anchor) (pole j)
  have uDep : dependence (fun j => perturb Audit.anchorWeight t j / form j u) := by
    intro k
    have term (j : Mark) : perturb Audit.anchorWeight t j / form j u =
        x t 0 * (perturb Audit.anchorWeight t j / form j (x t)) := by
      simp only [scaleForm, div_eq_mul_inv, mul_inv_rev, inv_inv]
      ac_rfl
    rw [show (∑ j : Mark, (perturb Audit.anchorWeight t j / form j u) * coefficient j k) =
          x t 0 * (∑ j : Mark, (perturb Audit.anchorWeight t j / form j (x t)) * coefficient j k) by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [term]
      ac_rfl]
    rw [stat k, mul_zero]
  let native := movingCriticalFibreEval t (ψ t) graphEval hu ht (bal t) hw
  have posRead (k : G) : native
      (Ideal.Quotient.mk (criticalIdeal (perturb Audit.anchorWeight t)) (xVar k)) = u k :=
    moving_critical_fibre_eval_position t (ψ t) graphEval hu ht (bal t) hw k
  have invRead (j : Mark) : native
      (Ideal.Quotient.mk (criticalIdeal (perturb Audit.anchorWeight t)) (inverseVar j)) =
        (form j u)⁻¹ :=
    moving_critical_fibre_eval_inverse t (ψ t) graphEval hu ht (bal t) hw j
  let : (RingHom.ker native.toRingHom).IsPrime := RingHom.ker_isPrime native.toRingHom
  have scalar : Localization.AtPrime (RingHom.ker native.toRingHom) ≃ₐ[ℂ] ℂ :=
    movingCriticalPointScalar t (ψ t) F graphEval hi hd hu ht (bal t) hw
  exact archive_cleared_point_finrank (D.perturb t) (perturb Audit.anchorWeight t)
    rfl (axisRead t) (readWeight t) u u0 uPole ((stationary t u).mpr ⟨uPole, uDep⟩)
    native posRead invRead scalar

end
end RF.CyclicRootRoles.At22.Nearby
