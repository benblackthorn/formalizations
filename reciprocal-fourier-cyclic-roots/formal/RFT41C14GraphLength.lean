module

public import RFT41C14GraphBack
public import RFT41C14TrimDirect

public section

/- The physical time-zero affine scheme, compared as full algebras.
   The support guard is explicit; no certified numerical total,
   outer Scheme wrapper, or external projectiveRankEuler is used. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Physical
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

open CyclicLocalizationFragment.LogChart
variable {q : ℂ}

/-- Central graph algebra identified with the reduced time-zero algebra. -/
def timeEquiv (hq : q^14 = 1) :
    atlas q Nonresonant.central ≃ₐ[ℂ] TimeZero 14 q :=
  (graphEquiv q).trans (Isolate.Trim.directTime hq)

theorem time_degree (hq : q^14 = 1) (safe : NoSupport q) :
    Module.Finite ℂ (TimeZero 14 q) ∧
    (Module.finrank ℂ (TimeZero 14 q) : ℤ)
      = -sum14 q := by
  obtain ⟨h,e⟩ := central_degree safe
  let : Module.Finite ℂ (atlas q Nonresonant.central) := h
  let P := timeEquiv hq
  refine ⟨Module.Finite.of_surjective P.toLinearEquiv.toLinearMap P.surjective,?_⟩
  rw [← P.toLinearEquiv.finrank_eq]
  exact e

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Physical
