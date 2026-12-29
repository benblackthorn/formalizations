module

public import Cyc22EraseDegreeMatchInterface
public import RFT21CapSpanInterface
public import RFT21DeletionProjectInterface

public section

/- Test each subset of the 44 original addresses, not a quotient
   by equal characters, Fourier shifts, or row scalings. -/
noncomputable section
namespace Cyc22.LengthInterface.Nonresonant
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
open scoped BigOperators Classical

variable (q : ℂ)

theorem rank_law : Cap.Marginal (Cap.rowRank (L q)) := by
  let E := Cap.coordinates G
  let : Module.Finite ℂ (Cap.Test G) :=
    Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective
  exact Cap.row_law (L q)

theorem off_anchor : tone ≠ origin := by simp [tone,origin]

theorem no_coloop : spike tone ∉ V q := by
  intro h
  obtain ⟨x,hx⟩ := h
  have z (i : G) : x i = 0 := by
    have a := congrFun hx (.inl i)
    change x i = spike tone (.inl i) at a
    simpa [spike,Cap.pulse,tone] using a
  have a := congrFun hx (.inr 0)
  simp [at_frequency,z,spike,Cap.pulse,tone] at a

theorem no_loop : ∃ v : V q, v.val tone ≠ 0 := by
  refine ⟨⟨_,member q (Cap.pulse G 0)⟩,?_⟩
  change embed q (Cap.pulse G 0) (.inr 0) ≠ 0
  rw [pulse_at,original]
  simp

end Cyc22.LengthInterface.Nonresonant
end
