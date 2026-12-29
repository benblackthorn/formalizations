module

public import RFRankOneScalar
public import RFEulerInvariant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Fintype.BigOperators

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.RankOne

open Module Compactness Decone Fibre

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (η : I → ℂ)

open Euler Escape

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem rows_top (hn : finrank ℂ E = 1) (hl : ∀ i, L i ≠ 0) {J : Finset I}
    (hj : J.Nonempty) : rows L J = ⊤ := by
  obtain ⟨i, hi⟩ := hj
  have hd : finrank ℂ (Dual ℂ E) = 1 := (Subspace.dual_finrank_eq).trans hn
  apply top_unique
  intro x _
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hd (hl i) x
  exact (rows L J).smul_mem c (row_mem L J i hi)

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem signed (hn : finrank ℂ E = 1) (hl : ∀ i, L i ≠ 0) : beta L = 1 := by
  unfold beta projectiveEuler
  rw [hn, Nat.sub_self, pow_zero, one_mul, Fintype.sum_eq_single (∅ : Finset I)]
  · have hz : rows L ∅ = ⊥ := by simp [rows]
    rw [hz, finrank_bot, Finset.card_empty, pow_zero, Nat.cast_zero, Nat.cast_one,
      sub_zero, one_mul]
  · intro J hj
    rw [rows_top hn hl (Finset.ne_empty_iff_nonempty.mp hj), finrank_top,
      Subspace.dual_finrank_eq, hn, sub_self, mul_zero]

omit [DecidableEq I] in
/-- Exact induction base. The decone equations are used for arbitrary
weights here, even when none would satisfy the unbalanced assumptions. -/
theorem base [Nonempty I] (hn : finrank ℂ E = 1) (hl : ∀ i, L i ≠ 0) :
    CriticalLength L η (beta L) := by
  refine ⟨Or.inl (patch_exists hl), fun Q => ?_⟩
  obtain ⟨hf, he⟩ := length Q η hn hl
  exact ⟨hf, by rw [he, Nat.cast_one, signed hn hl]⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.RankOne
