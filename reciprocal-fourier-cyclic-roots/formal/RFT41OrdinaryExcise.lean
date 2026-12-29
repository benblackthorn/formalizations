module

public import RFT41OrdinarySmall
public import RFT41OrdinaryTerminal

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E)

/-- This remains an explicit open-cover input. It says the natural
chain comparison induces an isomorphism on homology, not on chains. -/
abbrev SmallOpen (H : Set E) : Prop :=
  ∀ {p q : Set E}, Piece p → Piece q →
    relOpen (H ∩ p ∪ H ∩ q) (H ∩ p) →
    relOpen (H ∩ p ∪ H ∩ q) (H ∩ q) →
    _root_.QuasiIso (comparison (H ∩ p) (H ∩ q))

omit [FiniteDimensional ℂ E] in
theorem small_open_mv {H : Set E} (h : SmallOpen H) : OpenMV H :=
  fun hp hq op oq => connection_of_comparison _ _ (h hp hq op oq)

theorem excision_length (w : I → ℂ) (m : IsEmpty I ∨ ∃ j, SmallOpen (flat L j ∅))
    (he : spanRows L Finset.univ = ⊤)
    (hd : Function.Injective (fun i => LinearMap.ker (L i)))
    (hf : ∀ i, L i ≠ 0) (hw : ∀ i, w i ≠ 0) (ht : (∑ i, w i) = 0)
    (hc : ∀ R, balancedFlat L w R → circuit L R)
    (hn : ∀ R, balancedFlat L w R → nonzeroNormal L w R) :
    Tame (complement L) ∧
    criticalLength L w ((-1 : ℤ) ^ (finrank ℂ E - 1) * ordChi (complement L) -
      (Nat.card {R : Finset I // balancedFlat L w R} : ℤ)) := by
  refine ordinary_circuit_loss L w ?_ he hd hf hw ht hc hn
  rcases m with h | ⟨j, hj⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, small_open_mv hj⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
