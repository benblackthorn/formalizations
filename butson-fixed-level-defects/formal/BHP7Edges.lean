module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators

public section

/-! No orientation quotient is silently taken: the two copies of each
edge correspond to the original two distinct ordered pairs. -/

namespace Butson.EightGap

/-- Each unordered pair of distinct outer indices is stored in increasing order. -/
abbrev Edge (J : Type) [LinearOrder J] := { p : J × J // p.1 < p.2 }

variable {J : Type} [LinearOrder J]

/-- Classify an ordered pair by the diagonal or by one of two edge orientations. -/
def locate (a b : J) : J ⊕ (Edge J ⊕ Edge J) :=
  if eq : a = b then .inl a
  else if lt : a < b then .inr (.inl ⟨(a,b),lt⟩)
  else .inr (.inr ⟨(b,a),lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm eq)⟩)

theorem diag_at (a : J) : locate a a = .inl a := by simp [locate]

theorem upper_at (p : Edge J) : locate p.val.1 p.val.2 = .inr (.inl p) := by
  rcases p with ⟨⟨a,b⟩,h⟩
  change a < b at h
  simp [locate, ne_of_lt h, h]

theorem lower_at (p : Edge J) : locate p.val.2 p.val.1 = .inr (.inr p) := by
  rcases p with ⟨⟨a,b⟩,h⟩
  change a < b at h
  simp [locate, ne_of_gt h, not_lt_of_ge (le_of_lt h)]

/-- Decode an outer index pair from its diagonal label or oriented edge. -/
def oriented (J : Type) [LinearOrder J] : (J ⊕ (Edge J ⊕ Edge J)) ≃ J × J where
  toFun := Sum.elim (fun a => (a,a)) (Sum.elim (fun p => p.val) (fun p => p.val.swap))
  invFun := fun p => locate p.1 p.2
  left_inv := by
    rintro (a | p | p)
    · exact diag_at a
    · exact upper_at p
    · exact lower_at p
  right_inv := by
    rintro ⟨a,b⟩
    rcases lt_trichotomy a b with lt | eq | gt
    · simp [locate, ne_of_lt lt, lt]
    · subst b
      simp [locate]
    · simp [locate, ne_of_gt gt, not_lt_of_ge (le_of_lt gt)]

theorem ordered_count (J : Type) [LinearOrder J] [Fintype J] :
    Fintype.card J + (Fintype.card (Edge J) + Fintype.card (Edge J)) =
      Fintype.card J ^ 2 := by
  simpa only [Fintype.card_sum, Fintype.card_prod, pow_two]
    using Fintype.card_congr (oriented J)

end Butson.EightGap
