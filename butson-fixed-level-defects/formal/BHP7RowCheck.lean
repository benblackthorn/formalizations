module

public section

/- No imported certificate or data.  L and R are the two actual functions
   in one exact row obligation.  Column bounds fail closed. -/
namespace Butson.EightGap.Spin.RowCheck

variable {I A : Type} {n : Nat}

/-- Equality of the two rows at each column below the stopping position. -/
@[expose] def Prefix (L R : I → Fin n → A) (i : I) (stop : Nat) : Prop :=
  ∀ j : Fin n, j.val < stop → L i j = R i j

/-- Test one column for equality and reject an out-of-range index. -/
@[expose] def cell [DecidableEq A] (L R : I → Fin n → A) (i : I) (k : Nat) : Bool :=
  if hk : k < n then
    if L i ⟨k, hk⟩ = R i ⟨k, hk⟩ then true else false
  else false

/-- Test equality on a consecutive interval beginning at column `a`. -/
@[expose] def chunk [DecidableEq A] (L R : I → Fin n → A) (i : I) (a : Nat) :
    Nat → Bool
  | 0 => true
  | w + 1 => if cell L R i (a + w) = true then chunk L R i a w else false

variable (L R : I → Fin n → A) (i : I)

theorem start : Prefix L R i 0 := by
  intro j hj
  exact False.elim (Nat.not_lt_zero j.val hj)

theorem finish (h : Prefix L R i n) : ∀ j, L i j = R i j :=
  fun j => h j j.isLt

theorem rows (h : ∀ x, Prefix L R x n) : ∀ x j, L x j = R x j :=
  fun x => finish L R x (h x)

variable [DecidableEq A]

theorem read_cell (j : Fin n) (ok : cell L R i j.val = true) : L i j = R i j := by
  rw [cell, dite_eq_left j.isLt] at ok
  change (if L i j = R i j then true else false) = true at ok
  by_cases h : L i j = R i j
  · exact h
  · rw [ite_eq_right h] at ok
    cases ok

theorem extend (a w : Nat) (base : Prefix L R i a) :
    chunk L R i a w = true → Prefix L R i (a + w) := by
  induction w with
  | zero => exact fun _ => base
  | succ w ih =>
    intro ok j hj
    rw [chunk] at ok
    by_cases hc : cell L R i (a + w) = true
    · rw [ite_eq_left hc] at ok
      have le : j.val ≤ a + w := Nat.le_of_lt_succ hj
      cases Nat.lt_or_eq_of_le le with
      | inl lt => exact ih ok j lt
      | inr eq =>
        rw [← eq] at hc
        exact read_cell L R i j hc
    · rw [ite_eq_right hc] at ok
      cases ok

end Butson.EightGap.Spin.RowCheck
