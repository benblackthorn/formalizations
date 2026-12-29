module

public import RFSVBasisGuards
public import RFSVBasisSmooth
public import RFSVMarkedTrace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import RFSVMarkedLift

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis

open Polynomial Special FiniteFibre

variable {B : Type*} [CommRing B] [Algebra ℂ B] [Algebra ℂ[X] B]
  [IsScalarTower ℂ ℂ[X] B] {n : ℕ} (β : Module.Basis (Fin n) ℂ[X] B)

open Filter Topology

theorem lift_basis_mark (b : B)
    (hb : reduceAt (0 : ℂ) B b * reduceAt (0 : ℂ) B b = reduceAt (0 : ℂ) B b) :
    ∃ c : ℂ → Col n, c 0 = fibreCoords β 0 b ∧ ContinuousAt c 0 ∧
      ContinuousAt (fun ε => table β ε (c ε)) 0 ∧
      ∀ᶠ ε : ℂ in 𝓝 0, table β ε (c ε) (c ε) = c ε := by
  apply lift_marked_idempotent _ _ (table_strict β) (fibreCoords β 0 b)
  · apply (fibreBasis β 0).injective
    rw [table_mul, fibreBasis_specialize, hb]
  · intro x y
    apply (fibreBasis β 0).injective
    rw [table_mul, table_mul, mul_comm]
  · intro x y z
    apply (fibreBasis β 0).injective
    simp only [table_mul, mul_assoc]

/-- The nearby idempotent is constructed analytically, and the same
neighbourhood of zero supplies both character tests. -/
theorem marked_projector [Module.Finite ℂ[X] B] (b : B)
    (hb : reduceAt (0 : ℂ) B b * reduceAt (0 : ℂ) B b = reduceAt (0 : ℂ) B b) :
    ∃ c : ℂ → Col n, ContinuousAt
        (fun ε => LinearMap.trace ℂ (Col n) (table β ε (c ε)).toLinearMap) 0 ∧
      ∀ᶠ ε : ℂ in 𝓝 0, table β ε (c ε) (c ε) = c ε ∧
        (∀ χ : AtLevel ε B →ₐ[ℂ] ℂ, Chosen b χ → χ (fibreBasis β ε (c ε)) ≠ 0) ∧
        (∀ χ : AtLevel ε B →ₐ[ℂ] ℂ, ¬ Chosen b χ → χ (fibreBasis β ε (c ε)) ≠ 1) := by
  obtain ⟨c, hcb, hc, hm, hid⟩ := lift_basis_mark β b hb
  obtain ⟨r, hr, hg⟩ := uniform_guards β b
  have hnear : ∀ᶠ ε : ℂ in 𝓝 0, dist (c ε) (fibreCoords β 0 b) < r := by
    rw [← hcb]
    exact Metric.continuousAt_iff'.mp hc r hr
  refine ⟨c, trace_continuousAt_zero _ hm, ?_⟩
  filter_upwards [hid, hg, hnear] with ε he hu hn
  exact ⟨he, hu _ hn⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis
