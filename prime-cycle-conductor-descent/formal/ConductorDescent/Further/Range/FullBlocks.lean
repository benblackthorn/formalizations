module

import ConductorDescent.Interval.Realization
public import ConductorDescent.Further.Range.Bags
public import ConductorDescent.Further.Range.Twins
public import ConductorDescent.Further.Range.Extraction

/-!
# The cycles within one row all have the same length

First compare all full blocks. For a negative row, compare the
shortened block with one of the remaining full blocks and use their
total length to exclude the two neighboring primes.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval

universe u

variable {k p q r h : ℕ} {G : Type u} {A B : G → ℂ} {X Y : Multiset ℂ}

variable [Group G] [Fintype G]

/-- The hypotheses needed from the corrected lists to compare blocks
of a single row. -/
structure Limits (k p : ℕ) (A B : G → ℂ) : Prop where
  odd : Odd k
  least : p = k.minFac
  lo : 11 ≤ p
  small : InPrimaryRange p (Fintype.card G + 1)
  row : IsRow k A
  lists : ∀ t : G, t ≠ 1 → Cycles k (rowBag (correctedList A B t))

theorem full_blocks (lim : Limits k p A B) (cyc : Cycles k X)
    (pos : 0 < X.card) (sub : X ≤ rowBag A) :
    ∃ r, Nat.Prime r ∧ r ∣ k ∧ Uniform k r X := by
  cases cyc with
  | nil => simp at pos
  | @cons q a qp qd ha Y tail =>
    have low : p ≤ q := lim.least ▸ Nat.minFac_le_of_dvd qp.two_le qd
    refine ⟨q, qp, qd, LengthCycles.cons (P := (· = q)) q a qp qd ha rfl (of_unique tail ?_)⟩
    intro r rp rd b hb part
    have high : p ≤ r := lim.least ▸ Nat.minFac_le_of_dvd rp.two_le rd
    have both := (add_le_add_right part (cycleBag q a)).trans sub
    have size := Multiset.card_le_card both
    rw [Multiset.card_add, card_cycleBag, card_cycleBag, card_rowBag] at size
    symm
    refine same_full lim.lo lim.small low high (lim.odd.of_dvd_nat qd)
      (lim.odd.of_dvd_nat rd) (by omega) ?_
    intro diff
    have cut := crossing_limit lim.odd lim.least lim.row lim.lists qp rp diff ha hb
      both le_rfl le_rfl (by rw [card_cycleBag]; exact qp.two_le)
        (by rw [card_cycleBag]; exact rp.two_le)
    rw [card_cycleBag, card_cycleBag] at cut
    exact cut

private theorem short_block (lim : Limits k p A B) (qp : q.Prime)
    (qd : q ∣ k) {a : ℂ} (ha : a ∈ roots k)
    (one : cycleBag q a = {1} + X) (eq : rowBag A = X + Y)
    (tail : Cycles k Y) : Uniform k q Y := by
  by_cases empty : Y = 0
  · rw [empty]
    exact .nil
  have yp : 0 < Y.card := Multiset.card_pos.mpr empty
  obtain ⟨r, rp, rd, full⟩ := full_blocks lim tail yp (by rw [eq]; exact le_add_self)
  obtain ⟨j, len⟩ := full.divides
  rw [mul_comm] at len
  have jp : 1 ≤ j := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at len; omega
  have xc := congrArg Multiset.card one
  rw [card_cycleBag, Multiset.card_add, Multiset.card_singleton] at xc
  have ac := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add] at ac
  have low : p ≤ q := lim.least ▸ Nat.minFac_le_of_dvd qp.two_le qd
  have high : p ≤ r := lim.least ▸ Nat.minFac_le_of_dvd rp.two_le rd
  have agree : q = r := by
    refine same_punctured lim.lo lim.small low high
      (lim.odd.of_dvd_nat (lim.least ▸ Nat.minFac_dvd k))
      (lim.odd.of_dvd_nat qd) (lim.odd.of_dvd_nat rd) jp (by omega) ?_
    intro diff
    cases full with
    | nil => exact (empty rfl).elim
    | cons v b vp _ hb vr _ =>
      subst v
      have sub : X + cycleBag r b ≤ rowBag A := by
        rw [eq]
        exact add_le_add_right le_self_add _
      have low' := lim.lo
      have bound := crossing_limit lim.odd lim.least lim.row lim.lists qp rp diff ha hb
        sub (by rw [one]; exact le_add_self) le_rfl (by omega) (by rw [card_cycleBag]; omega)
      rw [card_cycleBag, show X.card - 1 = q - 2 by omega] at bound
      exact bound
  rwa [agree]

theorem completed_blocks_uniform (lim : Limits k p A B)
    (cyc : Cycles k (rowBag (completedRow A))) :
    ∃ r, Nat.Prime r ∧ r ∣ k ∧ Uniform k r (rowBag (completedRow A)) := by
  have start : 1 ∈ rowBag (completedRow A) := by
    rw [Interval.Assembly.completed]
    exact Multiset.mem_cons_self _ _
  obtain ⟨q, a, U, V, qp, qd, ha, eq, pick, rest⟩ := marked cyc start
  have sites : rowBag A = U + V := by
    rw [Interval.Assembly.completed, ← Multiset.singleton_add, pick, add_assoc] at eq
    exact add_left_cancel eq
  refine ⟨q, qp, qd, ?_⟩
  rw [eq]
  exact LengthCycles.cons (P := (· = q)) q a qp qd ha rfl
    (short_block lim qp qd ha pick sites rest)


end ConductorDescent.Further.Range
