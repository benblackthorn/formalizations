module

public import RFT41DirectUnbalanced
public import RFEulerReceiver

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}

/-- T4.1 in the original labelled setup. The signed Euler number
is defined by the ambient projective inclusion-exclusion sum. -/
theorem boundary_circuit_loss_direct (L : I → Dual ℂ E) (w : I → ℂ)
    (he : Essential L) (hd : Distinct L) (hf : ∀ i, L i ≠ 0)
    (hw : ∀ i, w i ≠ 0) (ht : (∑ i, w i) = 0)
    (hc : ∀ R, Active L w R → RankCircuit L R)
    (hn : ∀ R, Active L w R → NormalWitness L w R) :
    CriticalLength L w (beta L - (Nat.card (Boundary L w) : ℤ)) :=
  Euler.boundary_circuit_loss L w he hd hf hw ht hc hn (supply L)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
