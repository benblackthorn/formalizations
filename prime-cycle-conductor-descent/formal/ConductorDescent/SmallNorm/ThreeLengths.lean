module

public import ConductorDescent.SmallNorm.Labels
public import ConductorDescent.Interval.LagCounts

/-!
# Lags with possible lengths seven, eleven and thirteen

Record the numbers of the three kinds of cycle in a decomposition.
A different length contributes at most one term to a prime subgroup.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval

variable {k q d : ℕ} {X : Multiset ℂ}

/-- Allow lengths seven and eleven, and allow thirteen only when `13 ≤ d`. -/
@[expose]
def ThreeLengths (d r : ℕ) : Prop := r = 7 ∨ r = 11 ∨ r = 13 ∧ 13 ≤ d

theorem small_lengths {m : ℕ} (hk : 0 < k) (least : 7 = k.minFac)
    (cyc : Cycles k X) (few : (powerImage m X).card ≤ d) (cap : d ≤ 13)
    (factors : ∀ r : ℕ, r.Prime → r ∣ m → ThreeLengths d r) :
    LengthCycles k (ThreeLengths d) X := by
  apply restrict_lengths hk cyc few
  intro r rp rd cond
  rcases cond with dv | small
  · exact factors r rp dv
  have low := Nat.minFac_le_of_dvd rp.two_le rd
  have test : ∀ i : Fin 14, 7 ≤ i.val → i.val.Prime →
      i.val = 7 ∨ i.val = 11 ∨ i.val = 13 := by decide
  have := test ⟨r, by omega⟩ (by dsimp; omega) rp
  dsimp only at this
  unfold ThreeLengths
  omega

theorem lengths_77 (hk : 0 < k) (least : 7 = k.minFac) (cyc : Cycles k X)
    (few : (powerImage 77 X).card ≤ d) (cap : d ≤ 13) :
    LengthCycles k (ThreeLengths d) X := by
  apply small_lengths hk least cyc few cap
  intro r rp rd
  rcases rp.dvd_mul.mp (show r ∣ 7 * 11 from rd) with h | h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq rp (by decide : Nat.Prime 7)).mp h)
  exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq rp (by decide : Nat.Prime 11)).mp h))

theorem lengths_1001 (hk : 0 < k) (least : 7 = k.minFac) (cyc : Cycles k X)
    (few : (powerImage 1001 X).card ≤ 13) : LengthCycles k (ThreeLengths 13) X := by
  apply small_lengths hk least cyc few le_rfl
  intro r rp rd
  rcases rp.dvd_mul.mp (show r ∣ 7 * 11 * 13 from rd) with h | h
  · rcases rp.dvd_mul.mp h with h | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq rp (by decide : Nat.Prime 7)).mp h)
    exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq rp (by decide : Nat.Prime 11)).mp h))
  exact .inr (.inr ⟨(Nat.prime_dvd_prime_iff_eq rp (by decide : Nat.Prime 13)).mp h, le_rfl⟩)

/-- Count base-subgroup terms with the same decomposition used for both primes. -/
theorem length_counts (hk : 0 < k) (h : LengthCycles k (ThreeLengths d) X) :
    ∃ a b c : ℕ, X.card = 7 * a + 11 * b + 13 * c ∧ (c = 0 ∨ 13 ≤ d) ∧
      powerCount 7 1 X ≤ 7 * a + b + c ∧ powerCount 11 1 X ≤ a + 11 * b + c := by
  induction h with
  | nil => exact ⟨0, 0, 0, by simp [powerCount]⟩
  | cons r z rp _ hz ok _ ih =>
    obtain ⟨a, b, c, len, cap, seven, eleven⟩ := ih
    rw [Multiset.card_add, card_cycleBag, powerCount_add, powerCount_add]
    rcases ok with rfl | rfl | ⟨rfl, hi⟩
    · have full := powerCount_le 7 1 (cycleBag 7 z)
      rw [card_cycleBag] at full
      have := powerCount_other hk.ne' (by decide : Nat.Prime 11) rp (by decide) 1 hz
      exact ⟨a + 1, b, c, by omega⟩
    · have full := powerCount_le 11 1 (cycleBag 11 z)
      rw [card_cycleBag] at full
      have := powerCount_other hk.ne' (by decide : Nat.Prime 7) rp (by decide) 1 hz
      exact ⟨a, b + 1, c, by omega⟩
    have := powerCount_other hk.ne' (by decide : Nat.Prime 7) rp (by decide) 1 hz
    have := powerCount_other hk.ne' (by decide : Nat.Prime 11) rp (by decide) 1 hz
    exact ⟨a, b, c + 1, by omega⟩

end ConductorDescent.SmallNorm
