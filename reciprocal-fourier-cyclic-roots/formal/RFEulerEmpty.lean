module

public import RFEulerInvariant
import Mathlib.LinearAlgebra.Dual.Lemmas

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Euler

open Module Filter Topology Escape Decone Loss

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem empty_rows [IsEmpty I] (L : I → Dual ℂ E) (J : Finset I) : rows L J = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨i, _, _⟩
  exact isEmptyElim i

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem empty_rank [IsEmpty I] (he : Essential L) : finrank ℂ E = 0 := by
  calc
    finrank ℂ E = finrank ℂ (rows L Finset.univ) := by
      rw [he, finrank_top, Subspace.dual_finrank_eq]
    _ = 0 := by rw [empty_rows, finrank_bot]

omit [FiniteDimensional ℂ E] in
theorem empty_formula [IsEmpty I] (he : Essential L) :
    beta L - (Nat.card (Boundary L w) : ℤ) = 0 := by
  let : IsEmpty (Boundary L w) := ⟨by
    intro r
    obtain ⟨i, _⟩ := r.property.1
    exact isEmptyElim i⟩
  have h : projectiveEuler L = 0 := by
    apply Finset.sum_eq_zero
    intro J _
    rw [empty_rank he, empty_rows, finrank_bot, sub_self, mul_zero]
  rw [beta, h, mul_zero, Nat.card_of_isEmpty, Nat.cast_zero, sub_zero]

omit [FiniteDimensional ℂ E] in
theorem has_decone_or_empty (he : Essential L) (hf : ∀ i, L i ≠ 0) (w : I → ℂ) :
    Nonempty (Patch L) ∨
      (finrank ℂ E = 0 ∧ beta L - (Nat.card (Boundary L w) : ℤ) = 0) := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    let : IsEmpty I := h
    exact Or.inr ⟨empty_rank he, empty_formula he⟩
  | inr h =>
    let : Nonempty I := h
    exact Or.inl (patch_exists hf)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Euler
