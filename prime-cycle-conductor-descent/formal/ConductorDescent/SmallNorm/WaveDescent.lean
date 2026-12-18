module

public import ConductorDescent.SmallNorm.WaveSides
import ConductorDescent.Applications.ProjectedEnergy

/-!
# Descent by all primes at least eleven

Vanishing of every coefficient means the two powered rows form
a Legendre pair again, now on the smaller alphabet. Their short
forms are preserved. Iterate until only primes three, five and
seven can occur.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {k m q : ℕ}

theorem short_descent (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) (left : ShortRow k (rowBag A))
    (right : ShortRow k (rowBag B)) (qp : q.Prime) (large : 11 ≤ q) (factor : k = q * m) :
    3 = m.minFac ∧ ((fun x => A x ^ q), (fun x => B x ^ q)) ∈ legendrePairs m G ∧
      ShortRow m (rowBag (fun x => A x ^ q)) ∧ ShortRow m (rowBag (fun x => B x ^ q)) := by
  obtain ⟨L, h⟩ := Wave.source ho least qp large size pair left right
  have ct := (Nat.coprime_primes qp (by decide : Nat.Prime 3)).mpr (by omega)
  have cf := (Nat.coprime_primes qp (by decide : Nat.Prime 5)).mpr (by omega)
  have third : 3 ∣ k → 3 ∣ m := fun e => ct.symm.dvd_of_dvd_mul_left (factor ▸ e)
  have fifth : 5 ∣ k → 5 ∣ m := fun e => cf.symm.dvd_of_dvd_mul_left (factor ▸ e)
  have image (z : ℂ) (hz : z ∈ roots k) : z ^ q ∈ roots m := by
    change (z ^ q) ^ m = 1
    rw [← pow_mul, ← factor]
    exact hz
  refine ⟨?_, ⟨fun x => image _ (pair.1 x), fun x => image _ (pair.2.1 x), ?_⟩,
    left.power_into ct cf third fifth image, right.power_into ct cf third fifth image⟩
  · have div : 3 ∣ m := third (by rw [least]; exact Nat.minFac_dvd k)
    have prime := Nat.minFac_prime (show m ≠ 1 from fun e =>
      (by decide : ¬3 ∣ 1) (e ▸ div))
    apply le_antisymm _ (Nat.minFac_le_of_dvd (by decide) div)
    rw [least]
    exact Nat.minFac_le_of_dvd prime.two_le (dvd_trans (Nat.minFac_dvd _)
      (factor.symm ▸ Nat.dvd_mul_left _ _))
  intro t ne
  have eq := h.formula t ne
  rw [powered_lag, h.vanish, mul_zero] at eq
  exact eq_neg_of_add_eq_zero_left eq

theorem short_small_primes (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) (left : ShortRow k (rowBag A))
    (right : ShortRow k (rowBag B)) :
    ∃ m, m ∣ k ∧ Odd m ∧ 3 = m.minFac ∧ (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 7) ∧
      ∃ C D : G → ℂ, (C, D) ∈ legendrePairs m G ∧ ShortRow m (rowBag C) ∧
        ShortRow m (rowBag D) := by
  induction k using Nat.strong_induction_on generalizing A B with
  | ind k ih =>
    by_cases small : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ 7
    · exact ⟨k, dvd_refl _, ho, least, small, A, B, pair, left, right⟩
    push Not at small
    obtain ⟨q, prime, div, more⟩ := small
    have large : 11 ≤ q := by
      obtain ⟨i, eq⟩ := ho.of_dvd_nat div
      have nine : q ≠ 9 := fun e => (by decide : ¬Nat.Prime 9) (e ▸ prime)
      omega
    obtain ⟨m, factor⟩ := div
    obtain ⟨min, next, a, b⟩ := short_descent ho least size pair left right prime large factor
    have sub : m ∣ k := by rw [factor]; exact Nat.dvd_mul_left _ _
    have less : m < k := by
      rw [factor]
      exact lt_mul_of_one_lt_left (ho.of_dvd_nat sub).pos prime.one_lt
    obtain ⟨n, divides, more⟩ := ih m less (ho.of_dvd_nat sub) min next a b
    exact ⟨n, dvd_trans divides sub, more⟩

end ConductorDescent.SmallNorm.Time.Ten
