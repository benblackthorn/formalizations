/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Caratheodory

/-! # Padding a convex combination with zero weights -/

@[expose] public section

namespace Commons.Geometry.Convex

open Set

/-- Given a convex combination `∑ i, w i • z i` of at most `n` terms (i.e. `Fintype.card ι ≤ n`),
one can re-index it by `Fin n`, padding with the dummy point `p` and weight `0`. -/
lemma exists_fin_sum_of_card_le {ι : Type*} [Fintype ι] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {n : ℕ} (h : Fintype.card ι ≤ n) (z : ι → E) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (p : E) :
    ∃ (y : Fin n → E) (t : Fin n → ℝ),
      (∀ i, y i ∈ Set.range z ∪ {p}) ∧ (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
        (∑ i, t i • y i) = ∑ i, w i • z i := by
  classical
  let m := Fintype.card ι
  let e : ι ≃ Fin m := Fintype.equivFin ι
  let G : ℕ → ℝ := fun k => if hk : k < m then w (e.symm ⟨k, hk⟩) else 0
  let Y : ℕ → E := fun k => if hk : k < m then z (e.symm ⟨k, hk⟩) else p
  have hGm : ∀ k : Fin m, G (k : ℕ) = w (e.symm k) := by
    intro k
    simp only [G, dite_eq_left k.isLt, Fin.eta]
  have hYm : ∀ k : Fin m, Y (k : ℕ) = z (e.symm k) := by
    intro k
    simp only [Y, dite_eq_left k.isLt, Fin.eta]
  have hsub : Finset.range m ⊆ Finset.range n := Finset.range_subset_range.mpr h
  refine ⟨fun i => Y i, fun i => G i, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases lt_or_ge (i : ℕ) m with hk | hk
    · left
      exact ⟨e.symm ⟨(i : ℕ), hk⟩, by simp only [Y, dite_eq_left hk]⟩
    · right
      simp only [Set.mem_singleton_iff]
      simp only [Y, dite_eq_right (not_lt.mpr hk)]
  · intro i
    rcases lt_or_ge (i : ℕ) m with hk | hk
    · simp only [G, dite_eq_left hk]
      exact hw _
    · simp only [G, dite_eq_right (not_lt.mpr hk)]
      exact le_refl 0
  · calc ∑ i : Fin n, G (i : ℕ)
        = ∑ k ∈ Finset.range n, G k := Fin.sum_univ_eq_sum_range G n
      _ = ∑ k ∈ Finset.range m, G k := by
            refine (Finset.sum_subset hsub ?_).symm
            intro k _ hk
            have hk' : ¬ (k < m) := by simpa using hk
            simp only [G, dite_eq_right hk']
      _ = ∑ k : Fin m, G (k : ℕ) := (Fin.sum_univ_eq_sum_range G m).symm
      _ = ∑ k : Fin m, w (e.symm k) := Finset.sum_congr rfl (fun k _ => hGm k)
      _ = ∑ i : ι, w i := Equiv.sum_comp e.symm w
      _ = 1 := hsum
  · calc ∑ i : Fin n, G (i : ℕ) • Y (i : ℕ)
        = ∑ k ∈ Finset.range n, G k • Y k := Fin.sum_univ_eq_sum_range (fun k => G k • Y k) n
      _ = ∑ k ∈ Finset.range m, G k • Y k := by
            refine (Finset.sum_subset hsub ?_).symm
            intro k _ hk
            have hk' : ¬ (k < m) := by simpa using hk
            simp only [G, dite_eq_right hk', zero_smul]
      _ = ∑ k : Fin m, G (k : ℕ) • Y (k : ℕ) :=
            (Fin.sum_univ_eq_sum_range (fun k => G k • Y k) m).symm
      _ = ∑ k : Fin m, w (e.symm k) • z (e.symm k) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [hGm k, hYm k]
      _ = ∑ i : ι, w i • z i := Equiv.sum_comp e.symm (fun i => w i • z i)


end Commons.Geometry.Convex
