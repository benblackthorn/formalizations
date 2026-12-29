module

public import RFT41StepResult
public import RFT41EulerZero

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

/-- Simultaneously prove finiteness and length on every original
gauge. Distinctness is intentionally not required in the induction. -/
abbrev Formula (L : I → Dual ℂ E) : Prop :=
  Essential L → (∀ i, L i ≠ 0) → ∀ w : I → ℂ, Good L w →
    ∀ P : Patch L, Module.Finite ℂ (P.Scheme w) ∧
      (finrank ℂ (P.Scheme w) : ℤ) = beta L

theorem old_formula (hd : rows L (Finset.univ.erase d) = ⊤) (hj : P.j ≠ d)
    (hn : ∀ i, L i ≠ 0) (ho : Good (old L d) (oldW P d hj)) (ih : Formula (old L d)) :
    (finrank ℂ (CoordRing (eraseRows P d)) : ℤ) = beta (old L d) := by
  rw [(deletion P d hj).toLinearEquiv.finrank_eq]
  exact (ih (spans_old d hd) (fun i => hn i.val) (oldW P d hj) ho (lower P d hj)).2

theorem wall_formula (hd : rows L (Finset.univ.erase d) = ⊤) (hj : P.j ≠ d)
    (hn : L d ≠ 0) (hs : Good (sliced L d) (oldW P d hj))
    (ih : (∀ i, sliced L d i ≠ 0) → Formula (sliced L d)) :
    (finrank ℂ (CoordRing (sliceRows P d)) : ℤ) = beta (sliced L d) := by
  by_cases h : ∀ i, sliced L d i ≠ 0
  · obtain ⟨Q, _, ⟨e⟩⟩ := restriction_exists P d hj hn (h (lower P d hj).j)
    rw [e.toLinearEquiv.finrank_eq]
    exact (ih h (spans_wall d hd hn) h (oldW P d hj) hs Q).2
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hz : sliced L d i = 0 := not_not.mp hi
    rw [(duplicate P d hn hz).2, Nat.cast_zero, zero_beta i hz]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
