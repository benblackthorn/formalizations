module

public import ConductorDescent.Applications.IntegerMotion
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import ConductorDescent.Applications.EqualConductors
import ConductorDescent.Applications.PowerStability
import ConductorDescent.Boundary.Roots

/-!
# An active motion gives arbitrarily large conductors

At a primitive root of order five to the n plus three, an active
height keeps its entire order. An anchor with order dividing
twenty-five cannot affect that last power of five.
-/

public section

namespace ConductorDescent.Motion

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {q M n : ℕ} {z : ℂ}

theorem powers {m : ℕ} (h : IsRow q A) (hd : q ∣ m)
    (hz : IsPrimitiveRoot z m) (U : Heights) :
    IsRow m (vary A U z) := by
  intro i
  have ha : (A i) ^ m = 1 := Boundary.letter_of_dvd hd (h i)
  change (A i * z ^ U i) ^ m = 1
  rw [mul_pow, ha, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    hz.pow_eq_one, one_zpow]

private theorem active_order (h : IsRow q A) (hq : q ∣ 25) (hu : Active U)
    (hz : IsPrimitiveRoot z (5 ^ (n + 3))) :
    ¬ IsRow (5 ^ (n + 2)) (vary A U z) := by
  intro hw
  obtain ⟨i, hi⟩ := hu
  have hd : q ∣ 5 ^ (n + 2) :=
    hq.trans (Nat.pow_dvd_pow 5 (by omega : 2 ≤ n + 2))
  have ha : (A i) ^ 5 ^ (n + 2) = 1 := Boundary.letter_of_dvd hd (h i)
  have he : (A i * z ^ U i) ^ 5 ^ (n + 2) = 1 := hw i
  have hζ : IsPrimitiveRoot (z ^ 5 ^ (n + 2)) 5 :=
    hz.pow (by positivity) (pow_succ 5 (n + 2))
  rw [mul_pow, ha, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
    zpow_natCast] at he
  exact hi ((hζ.zpow_eq_one_iff_dvd (U i)).mp he)

theorem Mobile.arbitrary (h : Mobile q M) (hq : q ∣ 25) (n : ℕ) :
    ∃ A B : CyclicTime 29 → ℂ,
      (A, B) ∈ normalizedPairs (5 ^ (n + 3)) (CyclicTime 29) ∧ rowConductor A = 5 ^ (n + 3) := by
  obtain ⟨A, B, U, V, hf, _, hu, _⟩ := h
  have hz := Boundary.root_primitive (5 ^ (n + 3)) (by positivity)
  have hn := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by positivity)
  have hd : q ∣ 5 ^ (n + 3) :=
    hq.trans (Nat.pow_dvd_pow 5 (by omega : 2 ≤ n + 3))
  have hp := (hf.circles _ hn).normalized (powers hf.first hd hz U) (powers hf.second hd hz V)
  refine ⟨_, _, hp, ?_⟩
  obtain ⟨b, _, hb, ha, _, hc⟩ := common_power_at_twenty_nine hp
  by_cases he : b = n + 3
  · exact ha.trans (congrArg (fun k => 5 ^ k) he)
  have hl : b ≤ n + 2 := by omega
  exact (active_order hf.first hq hu hz
    (normalized_subset_of_dvd (Nat.pow_dvd_pow 5 hl) hc).1.1).elim

end ConductorDescent.Motion
