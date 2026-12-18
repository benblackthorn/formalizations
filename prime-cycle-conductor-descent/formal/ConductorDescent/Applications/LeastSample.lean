module

public import ConductorDescent.Applications.LeastPrimitive
public import ConductorDescent.Applications.MotionEscape
import ConductorDescent.Applications.PowerStability
import ConductorDescent.Applications.EqualConductors

/-!
# Sampling a primitive motion

At a primitive root of order 5^a with a ≥ 2, an active site
still has full order after multiplication by a fifth root.
The two conductors must agree, so one active height suffices.
-/

public section

namespace ConductorDescent.MinimalMotion

open Motion

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {n : ℕ} {z : ℂ}

private theorem active_order (h : IsRow 5 A) (ha : Active U) (hn : 1 ≤ n)
    (hz : IsPrimitiveRoot z (5 ^ (n + 1))) : ¬IsRow (5 ^ n) (vary A U z) := by
  intro hh
  obtain ⟨i, hi⟩ := ha
  have hd : 5 ∣ 5 ^ n := dvd_pow_self 5 (by omega)
  have hm := Boundary.letter_of_dvd hd (h i)
  have hv : (A i * z ^ U i) ^ 5 ^ n = 1 := hh i
  have hw : IsPrimitiveRoot (z ^ 5 ^ n) 5 := hz.pow (by positivity) (pow_succ 5 n)
  rw [mul_pow, hm, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
    zpow_natCast] at hv
  exact hi ((hw.zpow_eq_one_iff_dvd (U i)).mp hv)

theorem sample (hf : Frame A B U V 5) (ha : Active U ∨ Active V) (hn : 1 ≤ n)
    (hz : IsPrimitiveRoot z (5 ^ (n + 1))) :
    (vary A U z, vary B V z) ∈ normalizedPairs (5 ^ (n + 1)) (CyclicTime 29) ∧
      rowConductor (vary A U z) = 5 ^ (n + 1) ∧ rowConductor (vary B V z) = 5 ^ (n + 1) := by
  have hd : 5 ∣ 5 ^ (n + 1) := dvd_pow_self 5 (by omega)
  have hm := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by positivity)
  have hp := ((hf.family (by decide)).circles _ hm).normalized
    (powers hf.first hd hz U) (powers hf.second hd hz V)
  obtain ⟨b, _, hb, hx, hy, hg⟩ := common_power_at_twenty_nine hp
  by_cases he : b = n + 1
  · rw [he] at hx hy
    exact ⟨hp, hx, hy⟩
  have hl := normalized_subset_of_dvd (Nat.pow_dvd_pow 5 (by omega : b ≤ n)) hg
  rcases ha with hu | hv
  · exact (active_order hf.first hu hn hz hl.1.1).elim
  exact (active_order hf.second hv hn hz hl.1.2.1).elim

end ConductorDescent.MinimalMotion
