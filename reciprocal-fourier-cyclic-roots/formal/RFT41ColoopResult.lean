module

public import RFT41ColoopVanishing
public import RFT41ColoopCancel

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

/-- No induction on an arrangement with deficient span. -/
theorem nonspanning (he : Essential L) (hd : rows L (Finset.univ.erase d) ≠ ⊤)
    (hj : P.j ≠ d) {w : I → ℂ} (hw : Good L w) :
    Module.Finite ℂ (P.Scheme w) ∧ (finrank ℂ (P.Scheme w) : ℤ) = beta L := by
  have hc := (separates_iff d he).mpr hd
  obtain ⟨hf, hr⟩ := coloop_algebra P d hc hw
  exact ⟨hf, by rw [hr, Nat.cast_zero, beta, coloop_euler P d hc hj, mul_zero]⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
