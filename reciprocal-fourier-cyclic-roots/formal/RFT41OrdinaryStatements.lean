module

public import RFT41OrdinaryDefinitions

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
open Module
open scoped Classical

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E) (w : I → ℂ)

/-- The labelled ordinary Euler-loss statement. -/
@[expose] def ordinaryClaim : Prop :=
  spanRows L Finset.univ = ⊤ →
  Function.Injective (fun i => LinearMap.ker (L i)) →
  (∀ i, L i ≠ 0) →
  (∀ i, w i ≠ 0) →
  (∑ i, w i) = 0 →
  (∀ R, balancedFlat L w R → circuit L R) →
  (∀ R, balancedFlat L w R → nonzeroNormal L w R) →
  Tame (complement L) ∧
  criticalLength L w ((-1 : ℤ) ^ (finrank ℂ E - 1) * ordChi (complement L) -
    (Nat.card {R : Finset I // balancedFlat L w R} : ℤ))

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
