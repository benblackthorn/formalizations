module

import ConductorDescent.Interval.Realization
public import ConductorDescent.Interval.Upper.TwoLengths
import ConductorDescent.Interval.ShortLengths
import ConductorDescent.Interval.EndpointRows

/-!
# Lists of even size

The negative list may reach four blocks, in which case the
endpoint result already fixes their length. Every other list
has two blocks and the crossing count forces equal lengths.
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

private theorem two_uniform (rp : r.Prime) (rd : r ∣ k) (two : TwoCycles k r X) :
    Uniform k r X := by
  obtain ⟨a, c, ha, hc, rfl⟩ := two
  exact LengthCycles.cons (P := (· = r)) r a rp rd ha rfl
    (by simpa using (LengthCycles.cons (P := (· = r)) r c rp rd hc rfl .nil))

private theorem four_uniform (rp : r.Prime) (rd : r ∣ k) (four : FourCycles k r X) :
    Uniform k r X := by
  obtain ⟨Y, Z, ⟨a, c, ha, hc, rfl⟩, two, rfl⟩ := four
  rw [add_assoc]
  exact LengthCycles.cons (P := (· = r)) r a rp rd ha rfl
    (LengthCycles.cons (P := (· = r)) r c rp rd hc rfl (two_uniform rp rd two))

variable [Group G]

theorem even_negative (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G)
    (negative : rowSum A = -1) (even : Even (Fintype.card G + 1)) :
    ∃ r, Nat.Prime r ∧ r ∣ k ∧ Minus k r A ∧
      (Fintype.card G + 1 = 2 * r ∨ r = p ∧ Fintype.card G + 1 = 4 * p) := by
  rcases b.hi.eq_or_lt with last | strict
  · have four := endpoint_row b.hk b.least b.lo (by omega) pair negative
    exact ⟨p, b.prime, b.pd, ⟨negative, four_uniform b.prime b.pd four⟩, .inr ⟨rfl, last⟩⟩
  have cyc := completed_cycles b.odd b.least b.hi pair.1 negative
  have hit : 1 ∈ rowBag (completedRow A) :=
    Multiset.mem_map.mpr ⟨none, Finset.mem_univ_val _, rfl⟩
  obtain ⟨r, a, U, V, rp, rd, ha, eq, marked, tail⟩ := marked cyc hit
  have ac := congrArg Multiset.card eq
  rw [card_rowBag, Fintype.card_option, Multiset.card_add, card_cycleBag] at ac
  have first := b.low rp rd
  have odd : Odd V.card := by
    obtain ⟨i, hi⟩ := even
    obtain ⟨j, hj⟩ := b.odd.of_dvd_nat rd
    exact ⟨i - j - 1, by omega⟩
  obtain ⟨qp, qd, c, hc, second⟩ := one_of_odd b.odd b.least tail odd (by omega)
  have sites : rowBag A = U + V := by
    rw [Interval.Assembly.completed, ← Multiset.singleton_add, marked, add_assoc] at eq
    exact add_left_cancel eq
  have uc := congrArg Multiset.card marked
  rw [card_cycleBag, Multiset.card_add, Multiset.card_singleton] at uc
  have agree := two_lengths b pair rp rd qp qd ha hc sites.ge
    (by rw [marked]; exact le_add_self) second.le (by omega) (by omega) (by omega)
  refine ⟨r, rp, rd, ⟨negative, two_uniform rp rd ?_⟩, .inl (by omega)⟩
  exact ⟨a, c, ha, hc, by rw [eq, second, ← agree]⟩

theorem even_positive (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G)
    (positive : rowSum A = 1) (even : Even (Fintype.card G + 1)) :
    ∃ r, Nat.Prime r ∧ r ∣ k ∧ Plus k r A ∧ Fintype.card G = 2 * r + 1 := by
  obtain ⟨X, eq, cyc, len⟩ := b.positive pair.1 positive
  have size := b.size
  have hi := b.hi
  obtain ⟨i, hi'⟩ := even
  have ex : Even X.card := ⟨i - 1, by omega⟩
  obtain ⟨r, q, rp, qp, rd, qd, total, a, ha, c, hc, part⟩ :=
    two_of_even b.odd b.least cyc (by omega) ex (by omega)
  have sub : cycleBag r a + cycleBag q c ≤ rowBag A := by rw [eq, part]; exact le_add_self
  have agree := two_lengths b pair rp rd qp qd ha hc sub le_rfl le_rfl
    (by rw [card_cycleBag]; omega) (by rw [card_cycleBag]; omega)
    (by rw [card_cycleBag, card_cycleBag]; omega)
  subst q
  exact ⟨r, rp, rd, ⟨positive, X, eq, two_uniform rp rd ⟨a, c, ha, hc, part⟩⟩, by omega⟩

end ConductorDescent.Interval.Upper
