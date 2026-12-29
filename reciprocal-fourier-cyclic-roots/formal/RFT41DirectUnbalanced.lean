module

public import RFT41DirectInduction

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A statement for the original labelled forms, including repeats.
Neither the Euler-rank conclusion nor finiteness is an input. -/
theorem unbalanced (L : I → Dual ℂ E) : Formula L :=
  within_all (Fintype.card I) I E L le_rfl

/-- Close the specific telescope used by the signed receiver.
Distinctness and previously known finiteness need not be used. -/
theorem supply (L : I → Dual ℂ E) : VarchenkoUnbalancedInput L := by
  intro he _ hn w hw ht hu P _
  exact (unbalanced L he hn w ⟨hw, ht, hu⟩ P).2

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
