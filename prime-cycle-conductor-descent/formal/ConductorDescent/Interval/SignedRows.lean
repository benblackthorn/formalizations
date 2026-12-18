module

public import ConductorDescent.Boundary.Shortage
import ConductorDescent.Boundary.Energy
import ConductorDescent.Boundary.Splitting

/-!
# Signs and the positive remainder

When both row sums of a Legendre pair over an odd alphabet are
nonzero, they can be phased independently to signs. A positive row
contains one whenever a shortage would exceed its length. Its
remaining letters then form a vanishing list.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

variable {k p : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}

/-- Any phase giving sum minus one is already the unique such phase. -/
theorem unique_phase {a : ℂ} (ha : a ∈ roots k) (sum : rowSum (phase a A) = -1) :
    IsUniqueNormalizingPhase k A a :=
  ⟨ha, sum, fun _ _ h => phase_unique A h sum⟩

/-- Oddness distinguishes the two possible signs of the phased sum. -/
theorem phase_to_sign (ko : Odd k) (dh : rowSum A ^ (2 * k) = 1) :
    ∃ a ∈ roots k, rowSum (phase a A) = -1 ∨ rowSum (phase a A) = 1 := by
  have nz : rowSum A ≠ 0 := letter_ne_zero (by have := ko.pos; omega : 2 * k ≠ 0) dh
  rw [pow_mul'] at dh
  rcases sq_eq_one_iff.mp dh with pos | neg
  · exact ⟨_, (invPhase ⟨rowSum A, pos⟩).2, .inr (by
      change rowSum (phase (rowSum A)⁻¹ A) = 1
      rw [rowSum_phase, inv_mul_cancel₀ nz])⟩
  · refine ⟨-(rowSum A)⁻¹, ?_, .inl (by simp [rowSum_phase, nz])⟩
    change (-(rowSum A)⁻¹) ^ k = 1
    rw [ko.neg_pow, inv_pow, neg]
    norm_num

/-- The sign choices preserve every pooled lag. -/
theorem signed_pair [Group G] (ko : Odd k) (pair : (A, B) ∈ legendrePairs k G)
    (nzA : rowSum A ≠ 0) (nzB : rowSum B ≠ 0) :
    ∃ a ∈ roots k, ∃ b ∈ roots k, (phase a A, phase b B) ∈ legendrePairs k G ∧
      (rowSum (phase a A) = -1 ∨ rowSum (phase a A) = 1) ∧
      (rowSum (phase b B) = -1 ∨ rowSum (phase b B) = 1) := by
  obtain ⟨ha, hb, lags⟩ := pair
  obtain ⟨da, db⟩ := rowSum_pow ko.pos ko A B ha hb lags nzA nzB
  obtain ⟨a, aroot, sa⟩ := phase_to_sign ko da
  obtain ⟨b, broot, sb⟩ := phase_to_sign ko db
  exact ⟨a, aroot, b, broot, ⟨phase_row a aroot A ha, phase_row b broot B hb,
    phase_lags ko.pos.ne' aroot broot (A := A) (B := B) lags⟩, sa, sb⟩

/-- On removing an actual one, a positive sum gives a vanishing bag. -/
theorem positive_remainder (hk : 0 < k) (least : p = k.minFac) (pp : p.Prime)
    (small : ∀ q, NextPrime k p q → Fintype.card G < (p - 1) * (q - 1))
    (row : IsRow k A) (sum : rowSum A = 1) :
    ∃ Y : Multiset ℂ, rowBag A = {1} + Y ∧ AllLetters k Y ∧ Y.sum = 0 := by
  have one : AllLetters k {1} := by
    intro z hz
    rw [Multiset.mem_singleton.mp hz]
    exact one_pow _
  have eq : ({1} : Multiset ℂ).sum = (rowBag A).sum := by
    rw [Multiset.sum_singleton]
    exact sum.symm
  have letters := letters_rowBag A row
  have le := contain_if_small hk least pp _ _ one letters pp.one_lt eq
    (by simpa only [card_rowBag, Multiset.card_singleton] using small)
  obtain ⟨Y, hY⟩ := exists_add_of_le le
  refine ⟨Y, hY, fun z hz => letters z (hY ▸ Multiset.mem_add.mpr (Or.inr hz)), ?_⟩
  rw [hY, Multiset.sum_add] at eq
  exact add_eq_left.mp eq.symm

/-- Before two completed cycles a shortage is always too expensive. -/
theorem small_for_positive (ko : Odd k) (least : p = k.minFac) (pp : p.Prime)
    (n : Fintype.card G + 1 ≤ 2 * p) (q : ℕ) (next : NextPrime k p q) :
    Fintype.card G < (p - 1) * (q - 1) := by
  have po := ko.of_dvd_nat (least ▸ Nat.minFac_dvd k : p ∣ k)
  have low := odd_ge_three pp po
  have pq := next.lt
  obtain ⟨i, pi⟩ := po
  obtain ⟨j, qj⟩ := ko.of_dvd_nat next.dvd
  have cap : 2 * (p + 1) ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

end ConductorDescent.Interval
