module

public import ConductorDescent.Interval.StrictCoverage
import ConductorDescent.Interval.AssemblyBags
import ConductorDescent.Interval.SignedRows

/-!
# Adding or removing one occurrence

Under the length bounds, a row phased to have sum ±1 splits into prime cycles
after adjustment. Its projected support covers all actual sites except possibly
the unit removed from a positive row.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k m c : ℕ} {G : Type u} [Fintype G] {A : G → ℂ} {X : Multiset ℂ}

/-- The row after either sign adjustment. -/
@[expose]
def Adjusted (A : G → ℂ) (X : Multiset ℂ) : Prop :=
  (rowSum A = -1 ∧ X = rowBag (completedRow A)) ∨
    (rowSum A = 1 ∧ rowBag A = {1} + X)

theorem adjusted_of_bound {p : ℕ} (ko : Odd k) (least : p = k.minFac) (pp : p.Prime)
    (hi : Fintype.card G + 1 ≤ 4 * p) (small : Fintype.card G < (p - 1) * (p + 1))
    (row : IsRow k A) (sign : rowSum A = -1 ∨ rowSum A = 1) :
    ∃ X, Adjusted A X ∧ Cycles k X := by
  rcases sign with neg | pos
  · exact ⟨_, .inl ⟨neg, rfl⟩, completed_cycles ko least (by omega) row neg⟩
  obtain ⟨X, eq, letters, zero⟩ := positive_remainder ko.pos least pp (fun q next => by
    obtain ⟨i, pi⟩ := ko.of_dvd_nat (least ▸ Nat.minFac_dvd k : p ∣ k)
    obtain ⟨j, qj⟩ := ko.of_dvd_nat next.dvd
    exact small.trans_le (Nat.mul_le_mul_left _ (by have := next.lt; omega))) row pos
  have len := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, Multiset.card_singleton] at len
  exact ⟨X, .inr ⟨pos, eq⟩, short_zero_cycles ko least X letters (by omega) zero⟩

theorem adjusted (ko : Odd k) (least : 7 = k.minFac) (hi : Fintype.card G ≤ 26)
    (row : IsRow k A) (sign : rowSum A = -1 ∨ rowSum A = 1) :
    ∃ X, Adjusted A X ∧ Cycles k X :=
  adjusted_of_bound ko least (by decide) (by omega) (by omega) row sign

theorem Adjusted.size (h : Adjusted A X) :
    X.card = Fintype.card G + 1 ∨ X.card + 1 = Fintype.card G := by
  rcases h with ⟨_, rfl⟩ | ⟨_, eq⟩
  · exact .inl (by rw [card_rowBag, Fintype.card_option])
  · have len := congrArg Multiset.card eq
    rw [card_rowBag, Multiset.card_add, Multiset.card_singleton] at len
    exact .inr (by omega)

theorem Adjusted.minus (h : Adjusted A X) (len : X.card = Fintype.card G + 1) :
    rowSum A = -1 ∧ X = rowBag (completedRow A) := by
  apply Or.resolve_right h
  rintro ⟨_, eq⟩
  have := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, Multiset.card_singleton] at this
  omega

theorem Adjusted.plus (h : Adjusted A X) (len : X.card + 1 = Fintype.card G) :
    rowSum A = 1 ∧ rowBag A = {1} + X := by
  apply Or.resolve_left h
  rintro ⟨_, rfl⟩
  rw [card_rowBag, Fintype.card_option] at len
  omega

theorem completed_cover (small : (powerImage m (rowBag (completedRow A))).card ≤ c) :
    Cover m c 0 (rowBag A) := by
  exact (cover_image small).sub (by rw [Assembly.completed]; exact Multiset.le_cons_self _ _)

theorem Adjusted.cover (h : Adjusted A X) (small : (powerImage m X).card ≤ c) :
    Cover m c 1 (rowBag A) := by
  rcases h with ⟨_, rfl⟩ | ⟨_, eq⟩
  · exact (cover_image small).sub (by rw [Assembly.completed]; exact Multiset.le_cons_self _ _)
  · obtain ⟨D, d, low⟩ := cover_image (e := 0) small
    refine ⟨D, d, ?_⟩
    rw [eq, mass_add, Multiset.card_add, Multiset.card_singleton]
    omega

end ConductorDescent.Interval.Strict
