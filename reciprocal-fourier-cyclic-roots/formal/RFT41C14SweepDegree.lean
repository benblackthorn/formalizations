module

public import RFT41C14SweepSame

public section

/- Keep the coefficient-ring cut and the field quotient distinct,
   then compare the two original marked endpoint algebras. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Sweep
open scoped Classical
open Recurrence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Plan.compare (D : Plan ι) :
    Module.finrank ℂ (Coords D.V D.o D.w) =
      Module.finrank ℂ (Coords D.V D.o D.target) := by
  obtain ⟨E,_⟩ := D.field_iso 0 (Or.inl rfl)
  obtain ⟨F,_⟩ := D.field_iso 1 (Or.inr rfl)
  have eq : Module.finrank ℂ (D.W 0) = Module.finrank ℂ (D.W 1) :=
    E.toLinearEquiv.finrank_eq.trans
      (D.endpoints_same.trans F.toLinearEquiv.finrank_eq.symm)
  unfold Plan.W at eq
  rwa [D.start,D.finish] at eq

end Deletion.Sweep
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint

namespace RF.T41.Fourteen.PhysicalLength.Nonresonant
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion

theorem central_degree {q : ℂ} (safe : NoSupport q) :
    Module.Finite ℂ (atlas q central) ∧
      (Module.finrank ℂ (atlas q central) : ℤ) = -sum14 q := by
  let D : Sweep.Plan Mark :=
    ⟨V q,origin,central,witness,central_sum,central_nonzero,no_pair safe,admissible_witness⟩
  have eq : Module.finrank ℂ (atlas q central) =
      Module.finrank ℂ (atlas q witness) := D.compare
  refine ⟨finite_central safe,?_⟩
  rw [eq]
  exact (generic_degree q admissible_witness).2

end RF.T41.Fourteen.PhysicalLength.Nonresonant
