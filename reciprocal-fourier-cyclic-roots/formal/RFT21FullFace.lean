module

public import RFT21IntervalLiteral
public import RFT21NegativeClasses
public import RFT21PrimeRead

public section

/- The unchanged Face predicate. In particular the final inequality
   remains inclusive; no generic rank or critical-degree hypothesis. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem full_face :
    _root_.Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.claim
      G := by
  obtain ⟨phase,scalar⟩ := finite_classes G
  exact ⟨phase,scalar,
    fun _ => ⟨ideal_finite G,Readback.ideal_dimension G,(Cap.beta_bounds G).2⟩,
    (fun _ => Prime.beta_prime G), negative_finite G⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
