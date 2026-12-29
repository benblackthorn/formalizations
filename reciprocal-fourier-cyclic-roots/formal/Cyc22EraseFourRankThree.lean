module

public import Cyc22EraseFourSparse
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover

open Module

/-- Four independent complex values cannot lie in a rational span of three.
The generators may repeat and may be zero. -/
theorem rank_three {H : Finset Key} (size : H.card = 4) {f : ↥H → ℂ}
    (li : LinearIndependent ℚ f) (a b d : ℂ)
    (all : ∀ t : Submodule ℚ ℂ, a ∈ t → b ∈ t → d ∈ t → ∀ i, f i ∈ t) : False := by
  classical
  let s : Finset ℂ := {a,b,d}
  let t : Submodule ℚ ℂ := Submodule.span ℚ (s : Set ℂ)
  have maxsize : s.card ≤ 3 := by
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    rw [Finset.card_singleton]
  have enter : ∀ i, f i ∈ t :=
    all t (Submodule.subset_span (by simp [s])) (Submodule.subset_span (by simp [s]))
      (Submodule.subset_span (by simp [s]))
  have le : Submodule.span ℚ (Set.range f) ≤ t := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact enter i
  change Submodule.span ℚ (Set.range f) ≤ Submodule.span ℚ (s : Set ℂ) at le
  have h : finrank ℚ (Submodule.span ℚ (Set.range f)) ≤ 3 := by
    exact (Submodule.finrank_mono le).trans
      ((finrank_span_finset_le_card (R := ℚ) s).trans maxsize)
  rw [finrank_span_eq_card li, Fintype.card_coe, size] at h
  exact (by decide : ¬ ((4 : ℕ) ≤ 3)) h

theorem signed_mem (t : Submodule ℚ ℂ) {a : ℂ} (ha : a ∈ t) (i j : Key) :
    Q i j * a ∈ t := by
  by_cases same : i = j
  · rw [same, Q_zero, zero_mul]
    exact t.zero_mem
  rcases Q_bit same with pos | neg
  · rw [pos, one_mul]
    exact ha
  · rw [neg, neg_one_mul]
    exact t.neg_mem ha

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
end
