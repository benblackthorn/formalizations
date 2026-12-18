module

public import ConductorDescent.Applications.LengthCycles
import ConductorDescent.Interval.ShortLengths

/-!
# Short prime partitions in vanishing rows

For least prime five or seven, an odd length below four times the least
prime is below three times the next prime. Unless one cycle fills
the row, a least-length cycle can therefore be removed first.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

variable {k p q r : ℕ} {X : Multiset ℂ}

/-- Extract one designated length or keep a decomposition omitting it. -/
theorem extract_cycle (cyc : Cycles k X) (q : ℕ) :
    (∃ a ∈ roots k, ∃ Y, Cycles k Y ∧ X = cycleBag q a + Y) ∨
      LengthCycles k (· ≠ q) X := by
  induction cyc with
  | nil => exact .inr .nil
  | cons r b rp rd hb tail ih =>
    by_cases e : r = q
    · exact .inl ⟨b, hb, _, tail, by rw [e]⟩
    rcases ih with ⟨a, ha, Y, hY, eq⟩ | other
    · exact .inl ⟨a, ha, _, .cons r b rp rd hb hY, by rw [eq, add_left_comm]⟩
    exact .inr (.cons r b rp rd hb e other)

/-- Two cycles of specified lengths, with the phases in the given alphabet. -/
@[expose]
def Two (k r s : ℕ) (X : Multiset ℂ) : Prop :=
  r ∣ k ∧ s ∣ k ∧ ∃ a ∈ roots k, ∃ b ∈ roots k, X = cycleBag r a + cycleBag s b

/-- Three cycles of specified lengths. -/
@[expose]
def Three (k p r s : ℕ) (X : Multiset ℂ) : Prop :=
  p ∣ k ∧ ∃ a ∈ roots k, ∃ Y, Two k r s Y ∧ X = cycleBag p a + Y

theorem sorted_two (ho : Odd k) (least : p = k.minFac) (cyc : Cycles k X)
    (pos : 0 < X.card) (even : Even X.card) (size : X.card < 4 * p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ p ≤ r ∧ r ≤ s ∧ r + s = X.card ∧ Two k r s X := by
  obtain ⟨r, s, rp, sp, rd, sd, len, a, ha, b, hb, form⟩ :=
    Interval.two_of_even ho least cyc pos even size
  have := Nat.minFac_le_of_dvd rp.two_le rd
  have := Nat.minFac_le_of_dvd sp.two_le sd
  rcases le_total r s with h | h
  · exact ⟨r, s, rp, sp, by omega, h, len, rd, sd, a, ha, b, hb, form⟩
  exact ⟨s, r, sp, rp, by omega, h, by omega, sd, rd, b, hb, a, ha,
    by rw [form, add_comm]⟩

private theorem short_with_lower_bound {P : ℕ → Prop} (ho : Odd k) (lst : LengthCycles k P X)
    (lower : ∀ r : ℕ, r.Prime → r ∣ k → P r → q ≤ r)
    (odd : Odd X.card) (size : X.card < 3 * q) :
    X.card.Prime ∧ X.card ∣ k ∧ ∃ a ∈ roots k, X = cycleBag X.card a := by
  cases lst with
  | nil => simp at odd
  | cons r a rp rd ha hr tail =>
    have := lower r rp rd hr
    rw [Multiset.card_add, card_cycleBag] at size
    rcases tail.at_most_one lower (by omega) with nil | ⟨s, b, _, sd, _, _, eq⟩
    · rw [nil, add_zero, card_cycleBag]
      exact ⟨rp, rd, a, ha, rfl⟩
    rw [eq, Multiset.card_add, card_cycleBag, card_cycleBag] at odd
    obtain ⟨i, hi⟩ := ho.of_dvd_nat rd
    obtain ⟨j, hj⟩ := ho.of_dvd_nat sd
    obtain ⟨l, hl⟩ := odd
    omega

/-- The odd length case when three larger cycles would not fit. -/
theorem odd_partition (ho : Odd k) (least : p = k.minFac) (pp : p.Prime)
    (cyc : Cycles k X) (odd : Odd X.card) (size : X.card < 4 * p)
    (next : ∀ r : ℕ, r.Prime → r ∣ k → r ≠ p → X.card < 3 * r) :
    (X.card.Prime ∧ X.card ∣ k ∧ ∃ a ∈ roots k, X = cycleBag X.card a) ∨
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ p ≤ r ∧ r ≤ s ∧ p + r + s = X.card ∧
      Three k p r s X := by
  rcases extract_cycle cyc p with ⟨a, ha, Y, tail, form⟩ | other
  · have hd : p ∣ k := by rw [least]; exact Nat.minFac_dvd k
    have len : X.card = p + Y.card := by rw [form, Multiset.card_add, card_cycleBag]
    obtain ⟨i, hi⟩ := ho.of_dvd_nat hd
    obtain ⟨j, hj⟩ := odd
    by_cases empty : Y.card = 0
    · rw [form, Multiset.card_eq_zero.mp empty, add_zero, card_cycleBag]
      exact .inl ⟨pp, hd, a, ha, rfl⟩
    obtain ⟨r, s, rp, sp, lo, rs, sum, ab⟩ :=
      sorted_two ho least tail (by omega) ⟨j - i, by omega⟩ (by omega)
    exact .inr ⟨r, s, rp, sp, lo, rs, by omega, hd, a, ha, Y, ab, form⟩
  exact .inl (short_with_lower_bound ho other (q := X.card / 3 + 1)
    (fun r rp rd ne => by have := next r rp rd ne; omega) odd (by omega))

end ConductorDescent.SmallNorm
