module

public import ConductorDescent.Applications.DavenportTransform

/-!
# A progression step at equality in Cauchy–Davenport

The step persists when a critical summand is extended to the
whole critical sum. Induct first on the size of the sum, then
on the smaller of the two inputs.
-/

public section

namespace ConductorDescent.Davenport

open Finset
open scoped Pointwise

variable {p : ℕ} {S T : Finset (ZMod p)}

/-- At most one site lacks a predecessor in some nonzero step. -/
@[expose]
def HasStep (T : Finset (ZMod p)) : Prop :=
  ∃ t : ZMod p, t ≠ 0 ∧ #T ≤ #(T ∩ (T + {t})) + 1

private theorem step_pair (hs : #S = 2) : HasStep S := by
  obtain ⟨x, y, hne, he⟩ := card_eq_two.mp hs
  refine ⟨x - y, sub_ne_zero.mpr hne, ?_⟩
  have h : x ∈ S ∩ (S + {x - y}) := by
    rw [mem_inter, mem_shift, sub_sub_cancel, he]
    simp
  have := card_pos.mpr ⟨x, h⟩
  omega

private theorem extend (hp : p.Prime) (hs : 2 ≤ #S) (ht : 2 ≤ #T)
    (hm : #(S + T) = #S + #T - 1) (hc : #(S + T) < p)
    (h : HasStep T) : HasStep (S + T) := by
  obtain ⟨t, hn, hl⟩ := h
  have hi : S + (T ∩ (T + {t})) ⊆ (S + T) ∩ (S + T + {t}) := by
    apply subset_inter
    · exact add_subset_add (Subset.refl S) inter_subset_left
    rw [add_assoc]
    exact add_subset_add (Subset.refl S) inter_subset_right
  have hj := (card_le_card hi).trans (card_le_card inter_subset_left)
  have hq := lower hp (by omega : 1 ≤ #S) (by omega : 1 ≤ #(T ∩ (T + {t})))
    (lt_of_le_of_lt hj hc)
  have := card_le_card hi
  exact ⟨t, hn, by omega⟩

private theorem ordered {S T : Finset (ZMod p)} (hp : p.Prime) (hs : 2 ≤ #S) (ht : #S ≤ #T)
    (hm : #(S + T) = #S + #T - 1) (hc : #(S + T) < p) : HasStep (S + T) := by
  by_cases he : #S = 2
  · rw [add_comm]
    rw [add_comm, Nat.add_comm #S] at hm
    rw [add_comm] at hc
    exact extend hp (by omega) hs hm hc (step_pair he)
  by_cases hi : ∀ t : ZMod p, #(S ∩ (T + {t})) ≤ 1 ∨ #(S ∩ (T + {t})) = #S
  · obtain ⟨U, hu, ha, he'⟩ := smaller hp (by omega) ht hm hc hi
    have hl : #(S + U) < #(S + T) := by rw [he']; omega
    apply extend hp hs (by omega) hm hc
    rw [← he']
    rcases le_total #S #U with h | h
    · exact ordered hp hs h ha (hl.trans hc)
    rw [add_comm, Nat.add_comm #S] at ha
    rw [add_comm] at hl ⊢
    exact ordered hp hu h ha (hl.trans hc)
  push Not at hi
  obtain ⟨t, h₁, h₂⟩ := hi
  have : #(S ∩ (T + {t})) ≤ #S := card_le_card inter_subset_left
  obtain ⟨A, B, ha, ha', hb, hm', he'⟩ := transform hp hm hc t (by omega) (by omega)
  have hl : #(A + B) < p := he'.symm ▸ hc
  exact he' ▸ ordered hp ha (by omega : #A ≤ #B) hm' hl
termination_by (#(S + T), #S)
decreasing_by
  · exact Prod.Lex.left _ _ hl
  · exact Prod.Lex.left _ _ (by rw [add_comm U S]; exact hl)
  · rw [he']
    exact Prod.Lex.right _ ha'

/-- A nontrivial critical sum with at least two sites on each side
has a nonzero step covering all but one of its sites. -/
theorem critical_step (hp : p.Prime) (hs : 2 ≤ #S) (ht : 2 ≤ #T)
    (hm : #(S + T) = #S + #T - 1) (hc : #(S + T) < p) : HasStep (S + T) := by
  rcases le_total #S #T with h | h
  · exact ordered hp hs h hm hc
  rw [add_comm, Nat.add_comm #S] at hm
  rw [add_comm] at hc ⊢
  exact ordered hp ht h hm hc

end ConductorDescent.Davenport
