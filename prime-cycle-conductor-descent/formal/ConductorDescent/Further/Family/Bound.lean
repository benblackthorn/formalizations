module

public import ConductorDescent.Further.Family.Projection

/-!
# The two bounds for the retained gcd

On the primary projection the gcd is a prime power. On the original pair
any nontrivial gcd has a prime divisor at least as large as the least prime
of the alphabet.
-/

public section

namespace ConductorDescent.Further.Family

open Boundary

universe u

variable {G : Type u} {h k r L : ℕ} {g : ℕ}

theorem Small.primePower {a : ℕ} (size : Small h g) (prime : r.Prime)
    (odd : Odd r) (dvd : g ∣ r ^ a) :
    g ∣ r ^ Nat.log r (comparisonBound h) ∧
    ((if h = 4 then 19 else comparisonBound h) < r → g = 1) := by
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow prime).mp dvd
  by_cases zero : j = 0
  · simp [zero]
  have power := size.1 r j prime odd (Nat.pos_of_ne_zero zero) dvd_rfl
  have bound := size.2 r prime odd (dvd_pow_self r zero)
  exact ⟨pow_dvd_pow _ (Nat.le_log_of_pow_le prime.one_lt power),
    fun large => (Nat.not_lt_of_ge bound large).elim⟩

theorem Small.noPrime (size : Small h g) (odd : Odd k) (dvd : g ∣ k)
    (large : (if h = 4 then 19 else comparisonBound h) < k.minFac) : g = 1 := by
  by_contra ne
  have prime := Nat.minFac_prime ne
  have divides := Nat.minFac_dvd g
  have factor := divides.trans dvd
  exact Nat.not_lt_of_ge
    ((Nat.minFac_le_of_dvd prime.two_le factor).trans
      (size.2 _ prime (odd.of_dvd_nat factor) divides)) large

variable [Group G] [Fintype G]

theorem alphabet {m : ℕ} (dv : k ∣ m) {R : OrderedRows G}
    (pair : R ∈ normalizedPairs k G) : R ∈ normalizedPairs m G :=
  ⟨⟨fun x => letter_of_dvd dv (pair.1.1 x), fun x => letter_of_dvd dv (pair.1.2.1 x),
    pair.1.2.2⟩, pair.2⟩

theorem small_member [NeZero h] (pos : 0 < k) (odd : Odd k) (prime : r.Prime)
    (dvd : r ∣ k) {P : OrderedRows G} (rows : IsRow k P.1 ∧ IsRow k P.2)
    (sp : Partitions h r P) :
    let π := primaryProjection k r
    let Q := (π ∘ P.1, π ∘ P.2)
    let m := r ^ (1 + Nat.log r (comparisonBound h))
    (∃ R ∈ normalizedPairs k G, R ∈ normalizedPairs m G ∧ InUnitFamily R Q) ∧
    ((if h = 4 then 19 else comparisonBound h) < r → (normalizedPairs r G).Nonempty) := by
  intro π Q m
  let a := k.factorization r
  have ha : 0 < a := prime.factorization_pos_of_dvd pos.ne' dvd
  have split : r ^ a = r * r ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
  obtain ⟨qr, qs⟩ := project pos prime dvd rows sp
  obtain ⟨g, gd, small, R, pair, member⟩ := reduce prime.one_lt (pow_pos prime.pos a) split qr qs
  have divides : r * g ∣ r ^ a := by rw [split]; exact Nat.mul_dvd_mul_left _ gd
  have powers := small.primePower prime (odd.of_dvd_nat dvd) ((dvd_mul_left g r).trans divides)
  have mg : r * g ∣ m := by
    dsimp only [m]
    rw [pow_add, pow_one]
    exact Nat.mul_dvd_mul_left _ powers.1
  have kg := divides.trans (Nat.ordProj_dvd k r)
  refine ⟨⟨R, alphabet kg pair, alphabet mg pair, member⟩, fun large => ⟨R, ?_⟩⟩
  simpa only [powers.2 large, mul_one] using pair

end ConductorDescent.Further.Family
