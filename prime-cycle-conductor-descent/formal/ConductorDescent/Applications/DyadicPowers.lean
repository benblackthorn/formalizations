module

public import ConductorDescent.Applications.PureAt
public import ConductorDescent.Applications.JointRows

/-!
# Halving a parameter

Suppose the split-pair test holds at order ten. On a family over
order 5q, any two parameters giving this alphabet have a midpoint
giving it as well, when q is prime to five. A compatible angle for
a multiplier coprime to q must therefore vanish on every label.
-/

public section

namespace ConductorDescent

open Real

variable {A B : CyclicTime 24 → ℂ} {q d : ℕ} {h : ℂ → ℝ}

private theorem half_alphabet (h₂ : PureAt 2) (hq : q.Coprime 5) (hp : SplitPair 5 A B)
    (hw : IsRow (5 * q) (jointRow A B)) (ha : RowAngles (labels A) (labels B) d h)
    {t : ℝ} (ht : IsRow (5 * q) (tiltRow 5 h t (jointRow A B))) :
    IsRow (5 * q) (tiltRow 5 h (t / 2) (jointRow A B)) := by
  have hs : IsRow (10 * q) (tiltRow 5 h (t / 2) (jointRow A B)) := by
    intro x
    let z := jointRow A B x
    have he : tilt 5 h (t / 2) z ^ 2 = tilt 5 h t z * z := by
      simpa only [add_zero, tilt, zero_mul, turn_zero, mul_one] using tilt_midpoint h t 0 z
    change tilt 5 h (t / 2) z ^ (10 * q) = 1
    rw [show 10 * q = 2 * (5 * q) by omega, pow_mul, he, mul_pow,
      show tilt 5 h t z ^ (5 * q) = 1 from ht x, show z ^ (5 * q) = 1 from hw x, one_mul]
  rw [← joint_tilt] at hs ⊢
  obtain ⟨hu, hv⟩ := joint_alphabet.mp hs
  exact joint_alphabet.mpr ((hp.move ha _).remove_sign h₂ hq hu hv)

private theorem dyadic_zero {x : ℝ} (h : ∀ n : ℕ, turn (x / 2 ^ n) = 1) : x = 0 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|x| / π) (by norm_num : (1 : ℝ) < 2)
  have hl : |x / 2 ^ n| < π := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ n), div_lt_iff₀ (by positivity),
      mul_comm]
    exact (div_lt_iff₀ pi_pos).mp hn
  have he := turn_inj hl (by simpa using pi_pos : |(0 : ℝ)| < π) ((h n).trans turn_zero.symm)
  exact (div_eq_zero_iff.mp he).resolve_right (by positivity)

theorem pure_of_compatible (h₂ : PureAt 2) (hq : q.Prime) (h₅ : q.Coprime 5)
    (hp : SplitPair 5 A B) (hw : IsRow (5 * q) (jointRow A B))
    (ha : RowAngles (labels A) (labels B) d h) (hd : 0 < d) (hl : d < q) :
    IsRow 5 A ∧ IsRow 5 B := by
  have hpow (n : ℕ) : IsRow (5 * q) (tiltRow 5 h (1 / 2 ^ n) (jointRow A B)) := by
    induction n with
    | zero =>
      intro x
      let z := jointRow A B x
      have he := ha.recover _ (joint_label A B x)
        (by rw [norm_pow, hp.joint_norm, one_pow])
      have hz : z ^ (5 * q) = 1 := hw x
      change (z * turn (1 / 2 ^ (0 : ℕ) * h (z ^ 5))) ^ (5 * q) = 1
      rw [pow_zero, div_one, one_mul, show turn (h (z ^ 5)) = (z ^ 5) ^ d from he,
        mul_pow, hz, one_mul, pow_right_comm, pow_right_comm z, hz, one_pow, one_pow]
    | succ n ih =>
      rw [pow_succ, ← div_div]
      exact half_alphabet h₂ h₅ hp hw ha ih
  apply joint_alphabet.mp
  intro x
  let z := jointRow A B x
  have hz : z ^ (5 * q) = 1 := hw x
  have hzero : (↑(5 * q : ℕ) : ℝ) * h (z ^ 5) = 0 := by
    apply dyadic_zero
    intro n
    have he : (z * turn (1 / 2 ^ n * h (z ^ 5))) ^ (5 * q) = 1 := hpow n x
    rw [mul_pow, hz, one_mul, turn_pow] at he
    convert he using 2
    ring
  have ht := (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast
    (Nat.mul_pos (by decide : 0 < 5) hq.pos).ne')
  have hg : turn (h (z ^ 5)) = (z ^ 5) ^ d :=
    ha.recover _ (joint_label A B x) (by rw [norm_pow, hp.joint_norm, one_pow])
  rw [ht, turn_zero] at hg
  rw [pow_mul] at hz
  exact (pow_eq_one_iff_of_coprime (hq.coprime_iff_not_dvd.mpr
    fun h => hl.not_ge (Nat.le_of_dvd hd h))).mp ⟨hz, hg.symm⟩

end ConductorDescent
