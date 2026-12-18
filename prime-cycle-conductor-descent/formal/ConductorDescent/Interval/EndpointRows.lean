module

public import ConductorDescent.Interval.BlockCrossings
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.PrimeInventory

/-!
# Four equal cycles in a normalized row at the endpoint

A long cycle would leave a shorter prime cycle. At most eight
products cross in one direction at any lag, too few for all the
pairs of sites between these two cycles.
-/

public section

namespace ConductorDescent.Interval

open Boundary

open Finset
open scoped Classical

universe u

variable {k p : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

theorem odd_of_least (least : p = k.minFac) (lo : 2 < p) : Odd k := by
  apply Nat.odd_iff.mpr
  by_contra h
  have even : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
  have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) even
  omega

private theorem many_crossings {s t : ℕ} (lo : 11 ≤ p)
    (l : p + 1 ≤ s) (r : p + 1 ≤ t) (len : s + t = 4 * p - 1) :
    (4 * p - 1) * 8 < s * t := by
  have total : 4 * p = s + t + 1 := by omega
  have base : 0 ≤ ((s : ℤ) - (p + 1)) * (t - (p + 1)) :=
    mul_nonneg (by omega) (by omega)
  have width : 0 ≤ ((p : ℤ) - 11) ^ 2 := sq_nonneg _
  rw [← len]
  zify
  nlinarith

theorem block_total (ko : Odd k) (least : p = k.minFac) (lo : 7 ≤ p)
    (n : Fintype.card G ≤ 4 * p - 1) (pair : (A, B) ∈ legendrePairs k G)
    {q r : ℕ} (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r)
    {S T : Finset G} (dis : Disjoint S T) (l : Block A q S) (r : Block A r T) :
    S.card * T.card ≤ Fintype.card G * 8 := by
  have bound (t : G) : cuts S T t ≤ 8 := by
    by_cases ne : t = 1
    · have zero : (S.filter fun x => x * t ∈ T) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨u, v⟩ := mem_filter.mp hx
        rw [ne, mul_one] at v
        exact disjoint_left.mp dis u v
      simp [cuts, zero]
    have cyc := corrected_cycles ko least (.inr (.inr ⟨lo, n⟩)) pair ne
    have b := block_limit ko.pos.ne' least qp rp diff pair.1 l r t cyc
    exact Nat.le_of_mul_le_mul_left (by omega : p * cuts S T t ≤ p * 8) (by omega)
  rw [← cuts_sum]
  simpa using sum_le_sum (s := univ) fun t _ => bound t

/-- The completed row in any normalized endpoint pair has exactly
four cycles of length p. -/
theorem endpoint_row (hk : 1 < k) (least : p = k.minFac) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1) (pair : (A, B) ∈ legendrePairs k G)
    (sum : rowSum A = -1) : FourCycles k p (rowBag (completedRow A)) := by
  have ko := odd_of_least least (by omega)
  have pp : p.Prime := least ▸ Nat.minFac_prime hk.ne'
  obtain ⟨row, van⟩ := completed_zero pair.1 sum
  let X := rowBag (completedRow A)
  have mass : X.card = 4 * p := by rw [card_rowBag, Fintype.card_option]; omega
  have cyc := completed_cycles ko least (by omega) pair.1 sum
  rcases cyc.four_or_long ko pp least mass with done | ⟨q, a, qp, ha, big, sub⟩
  · exact done
  obtain ⟨Y, eq⟩ := exists_add_of_le sub
  have size : q + Y.card = 4 * p := by
    simpa only [X, eq, Multiset.card_add, card_cycleBag] using mass
  have pos : 0 < Y.card := by
    by_contra! h
    have e : q = 4 * p := by omega
    exact Nat.not_prime_mul (by decide : 4 ≠ 1) pp.ne_one (e ▸ qp)
  have zero : Y.sum = 0 := by
    change (rowBag (completedRow A)).sum = 0 at van
    rw [eq, Multiset.sum_add, cycle_sum qp, zero_add] at van
    exact van
  have letters : AllLetters k Y := fun z hz =>
    letters_rowBag _ row z (eq ▸ Multiset.mem_add.mpr (.inr hz))
  have tail := short_zero_cycles ko least Y letters (by omega) zero
  obtain ⟨r, b, rp, rd, hb, rfl⟩ := tail.one_if_short pos (by omega)
  rw [card_cycleBag] at size
  have low := Nat.minFac_le_of_dvd rp.two_le rd
  have ne : r ≠ p := by
    intro h
    have e : q = 3 * p := by omega
    exact Nat.not_prime_mul (by decide : 3 ≠ 1) pp.ne_one (e ▸ qp)
  obtain ⟨j, hj⟩ := ko.of_dvd_nat rd
  obtain ⟨m, hm⟩ := ko.of_dvd_nat (least ▸ Nat.minFac_dvd k : p ∣ k)
  obtain ⟨S, T, dis, total, l, r, hs, ht⟩ := completed_blocks hk.ne_zero qp rp ha hb eq
  have cap := block_total ko least (by omega) n.le pair qp rp (by omega) dis hs ht
  have many := many_crossings (s := S.card) (t := T.card) lo (by omega) (by omega) (by omega)
  omega

end ConductorDescent.Interval
