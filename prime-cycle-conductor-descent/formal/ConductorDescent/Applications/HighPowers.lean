module

public import ConductorDescent.Applications.JointRows
import ConductorDescent.Applications.ReducedAngles

/-!
# A finite test for high powers of five

Specialize to a pair over a bounded power of five. If these letters
have orders dividing `5 ^ b`, another point of the same family uses
only roots of order dividing `5 ^ (b + 1)`. Bounding that point in
turn loses one power of five from the original letters.
-/

public section

namespace ConductorDescent

variable {G : Type*} [Group G] [Fintype G]

private theorem gcd_divides {d m : ℕ} (hd : 0 < d) (hl : d < 5 ^ m) (a : ℕ) :
    5 * d.gcd (5 ^ a) ∣ 5 ^ m := by
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp (Nat.gcd_dvd_right d (5 ^ a))
  have hle := Nat.le_of_dvd hd (Nat.gcd_dvd_left d (5 ^ a))
  rw [hb] at hle
  have hlb : b < m := by
    by_contra! h
    exact hl.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 5) h).trans hle)
  rw [hb, ← pow_succ']
  exact Nat.pow_dvd_pow _ hlb

private theorem power_multiple (h : ℂ → ℝ) (t : ℝ) (z : ℂ) (n : ℕ)
    {q : ℕ} (hq : tilt 5 h t z ^ q = 1) :
    tilt 5 h ((1 - ↑(5 ^ n : ℕ)) * t) z ^ q = z ^ (5 ^ n * q) := by
  have he := congrArg (fun u : ℂ => u ^ q) (tilt_multiple h t z (5 ^ n))
  rw [mul_pow, mul_pow, hq, ← pow_mul, Nat.mul_comm (5 ^ n), pow_mul, hq, one_pow,
    mul_one, one_mul, ← pow_mul] at he
  exact he

variable {r : ℕ} {A B : G → ℂ} {h : ℂ → ℝ} {d : ℕ}

private theorem small_parameter {a m : ℕ} (hp : SplitPair r A B)
    (hw : IsRow (5 ^ a) (jointRow A B))
    (ha : RowAngles (labels A) (labels B) d h) (hd : 0 < d) (hl : d < 5 ^ m) :
    ∃ t, IsRow (5 ^ m) (tiltRow 5 h t (jointRow A B)) := by
  obtain ⟨t, ht⟩ := specialize_angle ha.recover hd (5 ^ a) (by decide : 0 < 5)
  refine ⟨t, fun x => ?_⟩
  obtain ⟨b, hb⟩ := gcd_divides hd hl a
  have he := ht _ (hp.joint_norm x) (hw x) (joint_label A B x)
  change tilt 5 h t (jointRow A B x) ^ 5 ^ m = 1
  rw [hb, pow_mul, he, one_pow]

/-- If one bounded alphabet has stabilized, a sufficiently small power
in the simultaneous approximation lowers any higher alphabet by a factor
of five. -/
theorem lower_by_tilt {n m b : ℕ} (hm : b + 1 ≤ m)
    (hb : normalizedPairs (5 ^ m) G ⊆ normalizedPairs (5 ^ b) G)
    (hp : SplitPair r A B) (hw : IsRow (5 ^ (n + (b + 1))) (jointRow A B))
    (ha : RowAngles (labels A) (labels B) d h) (hd : 0 < d) (hl : d < 5 ^ m) :
    IsRow (5 ^ (n + b)) (jointRow A B) := by
  have reduce (t : ℝ) (ht : IsRow (5 ^ m) (tiltRow 5 h t (jointRow A B))) :
      IsRow (5 ^ b) (tiltRow 5 h t (jointRow A B)) := by
    rw [← joint_tilt] at ht ⊢
    obtain ⟨h₁, h₂⟩ := joint_alphabet.mp ht
    have he := hb ((hp.move ha t).normalized h₁ h₂)
    exact joint_alphabet.mpr ⟨he.1.1, he.1.2.1⟩
  obtain ⟨t, ht⟩ := small_parameter hp hw ha hd hl
  have hbase := reduce t ht
  let s := (1 - ↑(5 ^ n : ℕ)) * t
  have hnext (x : G ⊕ G) : tilt 5 h s (jointRow A B x) ^ 5 ^ (b + 1) = 1 := by
    have hq : tilt 5 h t (jointRow A B x) ^ 5 ^ (b + 1) = 1 := by
      rw [pow_succ, pow_mul, show tilt 5 h t _ ^ 5 ^ b = 1 from hbase x, one_pow]
    unfold s
    rw [power_multiple h t _ n hq, ← pow_add]
    exact hw x
  have hs : IsRow (5 ^ m) (tiltRow 5 h s (jointRow A B)) := by
    obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 5 hm
    intro x
    change tilt 5 h s (jointRow A B x) ^ 5 ^ m = 1
    rw [hk, pow_mul, show tilt 5 h s _ ^ 5 ^ (b + 1) = 1 from hnext x, one_pow]
  intro x
  have hq : tilt 5 h s (jointRow A B x) ^ 5 ^ b = 1 := reduce s hs x
  unfold s at hq
  rw [power_multiple h t _ n (show tilt 5 h t _ ^ 5 ^ b = 1 from hbase x)] at hq
  change jointRow A B x ^ 5 ^ (n + b) = 1
  rw [pow_add]
  exact hq

end ConductorDescent
