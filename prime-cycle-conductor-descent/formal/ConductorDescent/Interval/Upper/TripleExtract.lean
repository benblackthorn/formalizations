module

import ConductorDescent.Interval.Realization
public import ConductorDescent.Interval.Upper.TripleRow
import ConductorDescent.Interval.ShortLengths

/-!
# Extracting the two remaining blocks
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

theorem triples (b : Bounds k p G) (row : IsRow k A)
    (odd : Odd (Fintype.card G + 1)) (sign : rowSum A = -1 ∨ rowSum A = 1)
    (no : ¬ Dominant A) : Nonempty (Triple k A) := by
  obtain ⟨i, hi⟩ := odd
  have size := b.size
  have limit := b.hi
  rcases sign with neg | pos
  · have cyc := completed_cycles b.odd b.least b.hi row neg
    have hit : 1 ∈ rowBag (completedRow A) :=
      Multiset.mem_map.mpr ⟨none, Finset.mem_univ_val _, rfl⟩
    obtain ⟨q, a, U, V, qp, qd, ha, eq, pick, tail⟩ := marked cyc hit
    have sz := congrArg Multiset.card eq
    rw [card_rowBag, Fintype.card_option, Multiset.card_add, card_cycleBag] at sz
    have sites : rowBag A = U + V := by
      rw [Interval.Assembly.completed, ← Multiset.singleton_add, pick, add_assoc] at eq
      exact add_left_cancel eq
    have nz : 0 < V.card := by
      by_contra! bad
      have zero := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero bad)
      rw [zero, add_zero] at eq
      refine no ⟨q, qp, by omega, a ^ q, ?_⟩
      have count := powerCount_cycle qp a
      rw [← eq, Interval.Assembly.completed, ← Multiset.singleton_add, powerCount_add] at count
      have low := powerCount_le q (a ^ q) ({1} : Multiset ℂ)
      rw [Multiset.card_singleton] at low
      omega
    obtain ⟨j, hj⟩ := b.odd.of_dvd_nat qd
    obtain ⟨r, s, rp, sp, rd, sd, _, c, hc, d, hd, cut⟩ :=
      two_of_even b.odd b.least tail nz ⟨i - j, by omega⟩ (by omega)
    exact ⟨⟨q, r, s, a, c, d, U, 1, qp, rp, sp, qd, rd, sd, ha, hc, hd,
      .inl ⟨rfl, neg, pick, by rw [sites, cut]⟩⟩⟩
  obtain ⟨X, eq, cyc, sz⟩ := b.positive row pos
  cases cyc with
  | nil => simp at sz; omega
  | @cons q a qp qd ha V tail =>
    rw [Multiset.card_add, card_cycleBag] at sz
    have nz : 0 < V.card := by
      by_contra! bad
      refine no ⟨q, qp, by omega, a ^ q, ?_⟩
      rw [eq, powerCount_add, powerCount_add, powerCount_cycle qp]
      omega
    obtain ⟨j, hj⟩ := b.odd.of_dvd_nat qd
    obtain ⟨r, s, rp, sp, rd, sd, _, c, hc, d, hd, cut⟩ :=
      two_of_even b.odd b.least tail nz ⟨i - j - 1, by omega⟩ (by omega)
    exact ⟨⟨q, r, s, a, c, d, cycleBag q a, 0, qp, rp, sp, qd, rd, sd, ha, hc, hd,
      .inr ⟨rfl, pos, rfl, by rw [eq, cut]⟩⟩⟩

end ConductorDescent.Interval.Upper
