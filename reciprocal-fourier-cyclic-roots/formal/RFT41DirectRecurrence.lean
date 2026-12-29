module

public import RFT41DirectCuts
public import RFT41ColoopResult

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

/-- Compare the two independently derived recurrences. The wall
keeps precisely the old occurrences; no coloop reaches this branch. -/
theorem spanning (hd : rows L (Finset.univ.erase d) = ⊤) (hj : P.j ≠ d)
    (hn : ∀ i, L i ≠ 0) (h₂ : 1 < finrank ℂ E) {w : I → ℂ} (hw : Good L w)
    (ih : Formula (old L d)) (ih' : (∀ i, sliced L d i ≠ 0) → Formula (sliced L d)) :
    Module.Finite ℂ (P.Scheme w) ∧ (finrank ℂ (P.Scheme w) : ℤ) = beta L := by
  obtain ⟨ho, hs⟩ := both_weights P d hd hj (hn d) h₂
  obtain ⟨_, hf, he⟩ := length_step P d hd hj hn h₂ hw
  refine ⟨hf, ?_⟩
  rw [he, Nat.cast_add, old_formula P d hd hj hn ho ih,
    wall_formula P d hd hj (hn d) hs ih', signed_step d (hn d) h₂]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
