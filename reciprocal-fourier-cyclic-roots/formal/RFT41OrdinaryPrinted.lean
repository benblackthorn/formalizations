module

public import RFT41OrdinaryExcision

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E)

omit [FiniteDimensional ℂ E] in
theorem open_smallQ (H : Set E) : SmallOpen H := by
  intro p q _ _ hp hq
  exact singular_open_pair (H ∩ p) (H ∩ q) hp hq

/-- Printed T4.1 with the ordinary, unreduced rational singular
Euler characteristic of the projective complement. -/
theorem singular_circuit_loss (w : I → ℂ)
    (he : spanRows L Finset.univ = ⊤)
    (hd : Function.Injective (fun i => LinearMap.ker (L i)))
    (hf : ∀ i, L i ≠ 0) (hw : ∀ i, w i ≠ 0) (ht : (∑ i, w i) = 0)
    (hc : ∀ R, balancedFlat L w R → circuit L R)
    (hn : ∀ R, balancedFlat L w R → nonzeroNormal L w R) :
    Tame (complement L) ∧
    criticalLength L w ((-1 : ℤ) ^ (finrank ℂ E - 1) * ordChi (complement L) -
      (Nat.card {R : Finset I // balancedFlat L w R} : ℤ)) := by
  refine excision_length L w ?_ he hd hf hw ht hc hn
  rcases isEmpty_or_nonempty I with h | hj
  · exact Or.inl h
  · exact Or.inr ⟨hj.some, open_smallQ _⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
