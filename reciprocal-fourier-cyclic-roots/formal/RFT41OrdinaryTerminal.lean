module

public import RFT41OrdinaryComparison
import RFT41FaceSolution

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E)

/-- Conditional topology-side comparison for the original length theorem.
The extra open-pair hypothesis is visible; the algebraic theorem is unchanged. -/
theorem ordinary_circuit_loss (w : I → ℂ) (m : OneGauge L)
    (he : spanRows L Finset.univ = ⊤)
    (hd : Function.Injective (fun i => LinearMap.ker (L i)))
    (hf : ∀ i, L i ≠ 0) (hw : ∀ i, w i ≠ 0) (ht : (∑ i, w i) = 0)
    (hc : ∀ R, balancedFlat L w R → circuit L R)
    (hn : ∀ R, balancedFlat L w R → nonzeroNormal L w R) :
    Tame (complement L) ∧
    criticalLength L w ((-1 : ℤ) ^ (finrank ℂ E - 1) * ordChi (complement L) -
      (Nat.card {R : Finset I // balancedFlat L w R} : ℤ)) := by
  obtain ⟨hf', hχ⟩ := projective_signed L m he
  refine ⟨hf', ?_⟩
  rw [← hχ]
  exact labelled_circuit_loss L w he hd hf hw ht hc hn

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
