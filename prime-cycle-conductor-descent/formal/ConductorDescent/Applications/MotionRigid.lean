module

public import ConductorDescent.Applications.IntegerMotion
public import ConductorDescent.Statements.ResidueWords
import ConductorDescent.Applications.MotionEscape
import ConductorDescent.Applications.PowerStability
import ConductorDescent.Boundary.Roots

/-!
# Stabilization leaves no nonconstant motion

Use a parameter whose order is a sufficiently large power of five.
If every point sampled this way has order dividing twenty-five,
every height is divisible by arbitrarily large powers of five.
-/

public section

namespace ConductorDescent.Motion

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {a : ℕ}

private theorem sampled (h : StableFrom 2) (hf : Family A B U V (5 ^ a))
    (n : ℕ) {z : ℂ} (hz : IsPrimitiveRoot z (5 ^ (n + a + 2))) :
    (vary A U z, vary B V z) ∈ normalizedPairs 25 (CyclicTime 29) := by
  have hd := Nat.pow_dvd_pow 5 (by omega : a ≤ n + a + 2)
  rw [show (25 : ℕ) = 5 ^ 2 by decide, ← h (n + a + 2) (by omega)]
  exact (hf.circles _ (Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one
    (by positivity))).normalized (powers hf.first hd hz U) (powers hf.second hd hz V)

private theorem all_powers (ha : IsRow 25 A)
    (hs : ∀ n : ℕ, ∀ z : ℂ, IsPrimitiveRoot z (5 ^ (n + a + 2)) →
      IsRow 25 (vary A U z)) (i : CyclicTime 29) : U i = 0 := by
  let n := (U i).natAbs
  let z := Boundary.root (5 ^ (n + a + 2))
  have hz : IsPrimitiveRoot z (5 ^ (n + a + 2)) := Boundary.root_primitive _ (by positivity)
  have hζ : IsPrimitiveRoot (z ^ 25) (5 ^ (n + a)) :=
    hz.pow (by positivity) (by rw [pow_add, Nat.mul_comm]; rfl)
  have he : (A i * z ^ U i) ^ 25 = 1 := hs n z hz i
  rw [mul_pow, show A i ^ 25 = 1 from ha i, one_mul, ← zpow_natCast, ← zpow_mul,
    mul_comm, zpow_mul, zpow_natCast] at he
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((hζ.zpow_eq_one_iff_dvd (U i)).mp he)
  rw [Int.natAbs_natCast]
  exact lt_of_lt_of_le Nat.lt_two_pow_self ((Nat.pow_le_pow_left (by decide : 2 ≤ 5) n).trans
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem stationary (h : StableFrom 2) (hf : Family A B U V (5 ^ a)) :
    (∀ i, U i = 0) ∧ (∀ i, V i = 0) := by
  have hp : (A, B) ∈ normalizedPairs 25 (CyclicTime 29) := by
    rw [show (25 : ℕ) = 5 ^ 2 by decide, ← h (a + 2) (by omega)]
    exact normalized_subset_of_dvd (Nat.pow_dvd_pow 5 (by omega : a ≤ a + 2)) hf.normalized
  exact ⟨all_powers (a := a) hp.1.1 (fun n _ hz => (sampled h hf n hz).1.1),
    all_powers (a := a) hp.1.2.1 (fun n _ hz => (sampled h hf n hz).1.2.1)⟩

end ConductorDescent.Motion
