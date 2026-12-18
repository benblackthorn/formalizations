module

import ConductorDescent.Interval.TimeOverlap
public import ConductorDescent.Interval.TimeCuts
import ConductorDescent.Interval.PrimeInventory

/-!
# Completing negative rows at order twenty-seven for least prime seven

A split into an eleven and a seventeen would force a length other than
seven at every nonidentity lag. At most six cycles would then remain
per lag, too few to accommodate the crossings. Hence adding one gives
four seven-cycles.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

variable {k q r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

private theorem eliminate (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 27)
    (pair : (A, B) ∈ legendrePairs k G) (qp : q.Prime) (rp : r.Prime)
    (big : 14 < q) (low : 7 ≤ r) (total : q + r = 28)
    {a b : ℂ} (ha : a ∈ roots k) (hb : b ∈ roots k)
    (eq : rowBag (completedRow A) = cycleBag q a + cycleBag r b) : False := by
  have sizes : q = 17 ∧ r = 11 := by
    have check : ∀ p : Fin 29, p.val.Prime →
        p.val = 2 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 7 ∨ p.val = 11 ∨
        p.val = 13 ∨ p.val = 17 ∨ p.val = 19 ∨ p.val = 23 := by decide
    have a := check ⟨q, by omega⟩ qp
    have b := check ⟨r, by omega⟩ rp
    dsimp only at a b
    omega
  obtain ⟨rfl, rfl⟩ := sizes
  obtain ⟨S, T, dis, size, l, r, left, right⟩ := completed_blocks ko.pos.ne' qp rp ha hb eq
  have cap : S.card * T.card ≤ (Fintype.card G - 1) * 6 := by
    apply capacity dis
    intro t ne
    obtain ⟨L, h, len⟩ := lag least n ko pair ne
    obtain ⟨u, hu, dv⟩ := h.force_two ko least n len pair.1 dis left right
      (by decide : 17 ∣ 187) (by decide) (by omega) (by omega) (by omega)
    exact (h.cross ko.pos.ne' pair.1 qp rp (by decide) left right).trans
      (h.six ko least len hu (by rintro rfl; exact (by decide : ¬7 ∣ 187) dv))
  rcases show S.card = 16 ∨ S.card = 17 by omega with he | he <;> rw [he] at cap <;> omega

theorem negative (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 27)
    (pair : (A, B) ∈ legendrePairs k G) (sum : rowSum A = -1) :
    FourCycles k 7 (rowBag (completedRow A)) := by
  obtain ⟨row, van⟩ := completed_zero pair.1 sum
  have cyc := completed_cycles ko least (by omega) pair.1 sum
  have mass : (rowBag (completedRow A)).card = 4 * 7 := by
    rw [card_rowBag, Fintype.card_option, n]
  rcases cyc.four_or_long ko (by decide : Nat.Prime 7) least mass with done |
      ⟨q, a, qp, ha, big, sub⟩
  · exact done
  obtain ⟨Y, eq⟩ := exists_add_of_le sub
  rw [eq, Multiset.card_add, card_cycleBag] at mass
  have pos : 0 < Y.card := by
    by_contra! h
    obtain rfl : q = 28 := by omega
    exact (by decide : ¬ Nat.Prime 28) qp
  have zero : Y.sum = 0 := by
    change (rowBag (completedRow A)).sum = 0 at van
    rw [eq, Multiset.sum_add, cycle_sum qp, zero_add] at van
    exact van
  have letters : AllLetters k Y := fun z hz =>
    letters_rowBag _ row z (eq ▸ Multiset.mem_add.mpr (.inr hz))
  have tail := short_zero_cycles ko least Y letters (by omega) zero
  obtain ⟨r, b, rp, rd, hb, rfl⟩ := tail.one_if_short pos (by omega)
  rw [card_cycleBag] at mass
  have low := Nat.minFac_le_of_dvd rp.two_le rd
  exact (eliminate ko least n pair qp rp big (by omega) mass ha hb eq).elim

end ConductorDescent.Interval.Time
