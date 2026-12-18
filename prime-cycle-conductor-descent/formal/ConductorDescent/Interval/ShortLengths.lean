module

public import ConductorDescent.Interval.LagCounts
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Test

/-!
# The first two cycle lengths

Below three cycles an odd total forces one cycle. Below four cycles
a positive even total forces two. In the latter case a prime other than
the mean length can occur at most once, and cannot occur if the mean
length itself is present.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

variable {k p q : ℕ} {X : Multiset ℂ}

/-- Odd total length below three least primes forces a single cycle. -/
theorem one_of_odd (ko : Odd k) (least : p = k.minFac) (cyc : Cycles k X)
    (odd : Odd X.card) (small : X.card < 3 * p) :
    X.card.Prime ∧ X.card ∣ k ∧ ∃ a ∈ roots k, X = cycleBag X.card a := by
  cases cyc with
  | nil => simp at odd
  | @cons r a rp rd ha Y tail =>
    obtain ⟨i, hi⟩ := ko.of_dvd_nat rd
    have low := Nat.minFac_le_of_dvd rp.two_le rd
    obtain ⟨j, hj⟩ := odd
    rw [Multiset.card_add, card_cycleBag] at small hj
    have nil : Y.card = 0 := by
      by_contra! ne
      obtain ⟨l, hl⟩ := tail.odd_of_short ko (by omega) (by omega)
      omega
    rw [Multiset.card_eq_zero.mp nil, add_zero, card_cycleBag]
    exact ⟨rp, rd, a, ha, rfl⟩

/-- Positive even total length below four least primes forces two
cycles, whose lengths need not be equal a priori. -/
theorem two_of_even (ko : Odd k) (least : p = k.minFac) (cyc : Cycles k X)
    (pos : 0 < X.card) (even : Even X.card) (small : X.card < 4 * p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ∣ k ∧ s ∣ k ∧ r + s = X.card ∧
      ∃ a ∈ roots k, ∃ b ∈ roots k, X = cycleBag r a + cycleBag s b := by
  cases cyc with
  | nil => simp at pos
  | @cons r a rp rd ha Y tail =>
    obtain ⟨i, hi⟩ := ko.of_dvd_nat rd
    have low := Nat.minFac_le_of_dvd rp.two_le rd
    obtain ⟨j, hj⟩ := even
    rw [Multiset.card_add, card_cycleBag] at small hj
    have odd : Odd Y.card := ⟨j - i - 1, by omega⟩
    obtain ⟨sp, sd, b, hb, eq⟩ := one_of_odd ko least tail odd (by omega)
    exact ⟨r, Y.card, rp, sp, rd, sd, by rw [Multiset.card_add, card_cycleBag],
      a, ha, b, hb, congrArg (cycleBag r a + ·) eq⟩

/-- In two cycles, a prime different from the mean accounts for at most
one whole cycle and one other entry. If the mean accounts for more than
two entries, neither cycle can have the other length. -/
theorem two_cycle_limit {H : ℕ} (ko : Odd k) (least : p = k.minFac) (cyc : Cycles k X)
    (pos : 0 < H) (size : X.card = 2 * H) (small : H < 2 * p)
    (qp : q.Prime) (ne : q ≠ H) :
    powerCount q 1 X ≤ q + 1 ∧
      (H.Prime → 2 < powerCount H 1 X → powerCount q 1 X ≤ 2) := by
  obtain ⟨r, s, rp, sp, _, _, len, a, ha, b, hb, eq⟩ :=
    two_of_even ko least cyc (by omega) ⟨H, by omega⟩ (by omega)
  have ar := powerCount_le q 1 (cycleBag r a)
  have bs := powerCount_le q 1 (cycleBag s b)
  rw [card_cycleBag] at ar bs
  have rq (diff : r ≠ q) := powerCount_other ko.pos.ne' qp rp diff 1 ha
  have sq (diff : s ≠ q) := powerCount_other ko.pos.ne' qp sp diff 1 hb
  rw [eq, powerCount_add, powerCount_add]
  constructor
  · have := qp.two_le
    by_cases e : r = q
    · have := sq (by omega)
      omega
    have := rq e
    by_cases f : s = q
    · omega
    have := sq f
    omega
  · intro hp high
    have same : r = H := by
      by_contra diff
      have := powerCount_other ko.pos.ne' hp rp diff 1 ha
      have := powerCount_other ko.pos.ne' hp sp (by omega) 1 hb
      omega
    exact Nat.add_le_add (rq (by omega)) (sq (by omega))

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

/-- At a nonidentity lag strictly before the boundary, the two-cycle
limit applies to the pooled products and their corrections. -/
theorem short_lag_limit (ko : Odd k) (least : p = k.minFac)
    (small : Fintype.card G + 1 < 2 * p) (pair : (A, B) ∈ legendrePairs k G)
    {t : G} (ht : t ≠ 1) (qp : q.Prime) (ne : q ≠ Fintype.card G + 1) :
    let X := rowBag (correctedList A B t)
    powerCount q 1 X ≤ q + 1 ∧
      ((Fintype.card G + 1).Prime → 2 < powerCount (Fintype.card G + 1) 1 X →
        powerCount q 1 X ≤ 2) := by
  have row := corrected_row (P := (A, B)) pair.1 pair.2.1 t
  have cyc := short_zero_cycles ko least _ (letters_rowBag _ row)
    (by rw [corrected_length]; omega) (corrected_zero pair ht)
  exact two_cycle_limit ko least cyc (by omega) (corrected_length A B t) small qp ne

end ConductorDescent.Interval
