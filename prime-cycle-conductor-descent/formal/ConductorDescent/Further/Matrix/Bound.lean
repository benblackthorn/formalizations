module

public import ConductorDescent.Further.Matrix.Joined
public import ConductorDescent.Further.Matrix.Separate
public import ConductorDescent.Further.Sharp

/-!
# The torsion bounds for comparison matrices

Use a mixed determinant if one is available, and two separate determinants
otherwise. The four-slot case also uses the sharper exclusion of 23.
-/

public section

namespace ConductorDescent.Further.Minors



private theorem no_mix {n : ℕ} {M : Comparisons 1 n} : ¬HasCross M := by
  rintro ⟨i, _, e, _⟩
  exact e (Subsingleton.elim _ _)

theorem without_cross {l n : ℕ} {M : Comparisons (l+1) n} (no : ¬HasCross M) :
    ∃ d, IsSmithExponent M d ∧
      ∀ q r : ℕ, q.Prime → Odd q → q ^ r ∣ d → q ^ r ≤ comparisonBound (l+1) := by
  obtain ⟨e, pos, kill, size⟩ := separate_bound no
  obtain ⟨d, h⟩ := minimal pos kill
  refine ⟨d, h, fun q r prime odd dvd => ?_⟩
  have le := size q r prime (dvd.trans (divides h kill))
  cases l with
  | zero => exact le
  | succ k =>
    have parity := Nat.odd_iff.mp (odd.pow (n := r))
    have even : Even (2 ^ (k+1) : ℕ) := Nat.even_pow.mpr ⟨by decide, by omega⟩
    have := Nat.even_iff.mp even
    exact le_trans (by omega) (pure_bound k)

private theorem only_one_prime :
    ∀ q : Fin 26, q.val.Prime → 19 < q.val → q.val = 23 := by decide

theorem max_prime {n d q : ℕ} (M : Comparisons 4 n)
    (smith : IsSmithExponent M d) (prime : q.Prime) (odd : Odd q) (dvd : q ∣ d) :
    q ≤ 19 := by
  by_cases yes : HasCross M
  · obtain ⟨d', h, bound⟩ := bounded_above yes
    have le : q ≤ 25 := bound q odd (dvd.trans (divides smith h.2.1))
    by_contra! gt
    have eq : q = 23 := only_one_prime ⟨q, by omega⟩ prime gt
    subst q
    exact not_twenty_three yes smith dvd
  obtain ⟨e, _, kill, size⟩ := separate_bound yes
  have one : q ^ 1 ∣ e := by simpa using dvd.trans (divides smith kill)
  have small : q ≤ 8 := by simpa using size q 1 prime one
  omega

end ConductorDescent.Further.Minors

namespace ConductorDescent

open Further.Minors

/-- Smith exponent and both upper bounds. -/
theorem comparison_torsion :
  ∀ (h n : ℕ) [NeZero h] (M : Comparisons h n),
    ∃ d, IsSmithExponent M d ∧
      (∀ q a : ℕ, q.Prime → Odd q → 1 ≤ a → q ^ a ∣ d → q ^ a ≤ comparisonBound h) ∧
      (HasCross M → ∀ u : ℕ, Odd u → u ∣ d → u ≤ comparisonBound h) := by
  intro h n nz M
  cases h with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ l =>
    by_cases yes : HasCross M
    · cases l with
      | zero => exact (no_mix yes).elim
      | succ k =>
        obtain ⟨d, t, every⟩ := bounded_above yes
        exact ⟨d, t, fun _ _ _ odd _ => every _ odd.pow, fun _ => every⟩
    obtain ⟨d, t, powers⟩ := without_cross yes
    exact ⟨d, t, fun q a hq oq _ => powers q a hq oq, fun cross => (yes cross).elim⟩

/-- Nineteen is the largest odd prime at four slots. -/
theorem four_slot_primes :
  (∀ (n : ℕ) (M : Comparisons 4 n) (d q : ℕ), IsSmithExponent M d →
    q.Prime → Odd q → q ∣ d → q ≤ 19) ∧
  ∃ (n : ℕ) (M : Comparisons 4 n), IsSmithExponent M 19 := by
  obtain ⟨n, M, _, h⟩ := Further.Doubling.nineteen
  exact ⟨fun _ M _ _ => max_prime M, n, M, h⟩

end ConductorDescent
