module

public import WalshRank

import WGLeaves

/-! # Coset leaves and conjunctions -/

public section
noncomputable section
open Classical

namespace WalshRank.Gates

/-- A coset of a binary subspace is tested by equality of two quotient labels. -/
theorem affine_leaf : AffineLeaf := by
  intro n H p
  let leftLabel (x : Word n) : (Word n × Word n) ⧸ H :=
    Submodule.Quotient.mk (x, 0)
  let rightLabel (y : Word n) : (Word n × Word n) ⧸ H :=
    Submodule.Quotient.mk (p - (0, y))
  have hlabel (x y : Word n) : leftLabel x = rightLabel y ↔ (x, y) - p ∈ H := by
    simp only [leftLabel, rightLabel, Submodule.Quotient.eq, sub_sub_eq_add_sub,
      Prod.mk_add_mk, add_zero, zero_add]
  simpa only [hlabel] using equality_leaf n _ leftLabel rightLabel

private theorem computes_isSign {n S t d : ℕ} {f : Table n} (h : Computes S t d f) :
    IsSign f := by
  induction h with
  | input h => exact h.1
  | neg _ ih =>
    intro x y
    rcases ih x y with h | h
    · exact Or.inr (by simp [h])
    · exact Or.inl (by simp [h])
  | join g _ _ _ =>
    intro x y
    by_cases h : ∃ i, g i x y = -1
    · exact Or.inr (by simp [gate, phase, h])
    · exact Or.inl (by simp [gate, phase, h])

/-- Conjunction uses one OR gate between input and output negations. -/
theorem and_closure : AndClosure := by
  intro n S t d m g hm hg
  have hgate : -gate (fun i => -g i) = (fun x y => phase (∀ i, g i x y = -1)) := by
    funext x y
    have hneg : (∃ i, (-g i) x y = -1) ↔ ¬ ∀ i, g i x y = -1 := by
      rw [not_forall]
      refine exists_congr fun i => ?_
      have hne : (1 : ℝ) ≠ -1 := ne_of_gt (neg_lt_self zero_lt_one)
      rcases computes_isSign (hg i) x y with h | h <;> simp [h, hne]
    change -phase (∃ i, (-g i) x y = -1) = phase (∀ i, g i x y = -1)
    rw [hneg]
    by_cases h : ∀ i, g i x y = -1 <;> simp [phase, h]
  rw [← hgate]
  exact (Computes.join (fun i => -g i) hm (fun i => (hg i).neg)).neg

end WalshRank.Gates
