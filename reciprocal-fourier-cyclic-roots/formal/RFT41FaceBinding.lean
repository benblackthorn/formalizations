module

public import RFT41FaceEquations
public import RFEulerInvariant

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41

open Module

open Escape Decone Loss Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (L : I → Dual ℂ E) (w : I → ℂ)

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem existence_same : Nonempty (Patch L) ↔ ∃ (j : I) (o : E), L j o = 1 :=
  ⟨fun ⟨P⟩ => ⟨P.j, P.o, P.unit⟩, fun ⟨j, o, h⟩ => ⟨⟨j, o, h⟩⟩⟩

omit [DecidableEq I] in
/-- Both directions use the same j and o. The empty ambient case is unchanged. -/
theorem critical_same (m : ℤ) : CriticalLength L w m ↔ criticalLength L w m := by
  constructor
  · intro h
    refine ⟨h.1.imp_left (existence_same L).mp, ?_⟩
    intro j o hjo
    let P : Patch L := ⟨j, o, hjo⟩
    exact (length_same P w m).mp (h.2 P)
  · intro h
    refine ⟨h.1.imp_left (existence_same L).mpr, ?_⟩
    intro P
    exact (length_same P w m).mpr (h.2 P.j P.o P.unit)

theorem statement_same :
    (Essential L → Distinct L → (∀ i, L i ≠ 0) → (∀ i, w i ≠ 0) → (∑ i, w i) = 0 →
      (∀ R, Active L w R → RankCircuit L R) →
      (∀ R, Active L w R → NormalWitness L w R) →
      CriticalLength L w (beta L - (Nat.card (Boundary L w) : ℤ))) ↔ claim L w := by
  constructor
  · intro h he hd hf hw ht hc hn
    exact (critical_same L w _).mp (h he hd hf hw ht hc hn)
  · intro h he hd hf hw ht hc hn
    exact (critical_same L w _).mpr (h he hd hf hw ht hc hn)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41
