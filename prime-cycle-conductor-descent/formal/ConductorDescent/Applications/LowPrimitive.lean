module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Detecting the full power of five

If the order of a root of unity divides 5^(a+1) but not 5^a,
then its order is 5^(a+1).
-/

public section

namespace ConductorDescent.AngleTests

theorem primitive {M : Type*} [CommMonoid M] {ζ : M} {a : ℕ}
    (hζ : ζ ^ 5 ^ (a + 1) = 1) (hn : ζ ^ 5 ^ a ≠ 1) : IsPrimitiveRoot ζ (5 ^ (a + 1)) := by
  have hd := orderOf_dvd_of_pow_eq_one hζ
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp hd
  have hk' : k = a + 1 := by
    by_contra h
    have hm : orderOf ζ ∣ 5 ^ a := by
      rw [he]
      exact Nat.pow_dvd_pow 5 (by omega : k ≤ a)
    exact hn (orderOf_dvd_iff_pow_eq_one.mp hm)
  rw [hk'] at he
  rw [show 5 ^ (a + 1) = orderOf ζ from he.symm]
  exact IsPrimitiveRoot.orderOf ζ

end ConductorDescent.AngleTests
