module

public import PSRandom
import Mathlib.Data.Nat.Choose.Bounds

/-! Integer bounds for the suffix length in adaptive coordinate restrictions. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem le_choose_of_factorial_mul_le {m n k : ℕ}
    (h : k.factorial * m ≤ (n + 1 - k) ^ k) : m ≤ n.choose k := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos k)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact h.trans (Nat.pow_sub_le_descFactorial n k)

private theorem choose_mono_to_middle {n i j : ℕ} (hij : i ≤ j) (hj : j ≤ n / 2) :
    n.choose i ≤ n.choose j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem suffix_pair_count {t : ℕ} (ht : 100 ≤ t) :
    t * (t / 100) ≤ (t - 1).choose 2 := by
  refine Nat.le_of_mul_le_mul_left ?_ Nat.zero_lt_two
  rw [Nat.two_mul_choose_two]
  calc
    2 * (t * (t / 100)) ≤ 2 * (2 * (t - 1) * (t / 100)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = (t - 1) * (4 * (t / 100)) := by
      rw [show (4 : ℕ) = 2 * 2 from rfl]
      ac_rfl
    _ ≤ (t - 1) * (t - 1 - 1) := Nat.mul_le_mul_left _ (by omega)

/-- The term of order `k + 1` in the binomial expansion of `2 ^ (t / 200)` eventually
bounds `t ^ k`. -/
private theorem fixed_power_le_two_pow (k : ℕ) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → t ^ k ≤ 2 ^ (t / 200) := by
  let C := (k + 1).factorial * 400 ^ k
  refine ⟨400 * (C + k + 1), ?_⟩
  intro t ht
  let x := t / 200 + 1 - (k + 1)
  have hx : t ≤ 400 * x := by omega
  have hC : C ≤ x := by omega
  refine le_trans ?_ (Nat.choose_le_two_pow (t / 200) (k + 1))
  apply le_choose_of_factorial_mul_le
  calc
    (k + 1).factorial * t ^ k ≤ (k + 1).factorial * (400 * x) ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)
    _ = x ^ k * C := by
      rw [Nat.mul_pow]
      unfold C
      ac_rfl
    _ ≤ x ^ k * x := Nat.mul_le_mul_left _ hC
    _ = x ^ (k + 1) := (Nat.pow_succ _ _).symm

/-- Half the available exponent covers the quadratic error bound and the union
of the three failure events, even after rounding down. -/
private theorem failure_exponent_le {G t : ℕ} (hG : G ≤ t) (ht : 400 ≤ t) :
    G ^ 2 / 400 + 2 ≤ t * (t / 200) := by
  have h := Nat.mul_le_mul_left t (show t + 2 ≤ 400 * (t / 200) by omega)
  rw [Nat.mul_add, ← pow_two, Nat.mul_left_comm t 400] at h
  have hsq := Nat.pow_le_pow_left hG 2
  omega

/-- For fixed degree, the suffix length `G + d` eventually supplies enough monomials
and enough bits for all coordinate choices with `⌊G²/400⌋ + 2` bits to spare. -/
theorem adaptive_restriction_scale : AdaptiveRestrictionScale := by
  intro d hd
  obtain ⟨T, hT⟩ := fixed_power_le_two_pow (d * 9)
  let M := T + 400 + d + 16 * d.factorial
  refine ⟨M ^ d, ?_⟩
  intro n hn G hlower hupper t
  have hG : M ≤ G := by
    have h := hn.trans (Nat.le_mul_of_pos_left n (Nat.factorial_pos d))
    exact Nat.le_of_lt_succ (lt_of_pow_lt_pow_left₀ d (Nat.zero_le _) (h.trans_lt hupper))
  have ht : 400 ≤ t := by omega
  have hcount : n ≤ t.choose d := by
    apply le_choose_of_factorial_mul_le
    rw [show t + 1 - d = G + 1 by omega]
    exact hupper.le
  refine ⟨by omega, ?_, hcount, ?_, ?_, ?_⟩
  · refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos d)
    calc
      d.factorial * (8 * t) ≤ d.factorial * (8 * (2 * G)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 16 * d.factorial * G := by
        rw [show (16 : ℕ) = 8 * 2 from rfl]
        ac_rfl
      _ ≤ G * G := Nat.mul_le_mul_right _ (by omega)
      _ = G ^ 2 := (pow_two _).symm
      _ ≤ G ^ d := Nat.pow_le_pow_right (by omega) hd
      _ ≤ d.factorial * n := hlower
  · calc
      t = t.choose 1 := (Nat.choose_one_right t).symm
      _ ≤ t.choose (d - 1) := choose_mono_to_middle (by omega) (by omega)
  · exact (suffix_pair_count (by omega : 100 ≤ t)).trans (choose_mono_to_middle hd (by omega))
  · have choices : n ^ (9 * t) ≤ 2 ^ (t * (t / 200)) := by
      rw [Nat.pow_mul, Nat.pow_mul' 2]
      apply Nat.pow_le_pow_left
      refine (Nat.pow_le_pow_left (hcount.trans (Nat.choose_le_pow t d)) 9).trans ?_
      rw [← Nat.pow_mul]
      exact hT t (by omega)
    have failure := failure_exponent_le (show G ≤ t by omega) ht
    refine (Nat.mul_le_mul choices (Nat.pow_le_pow_right (by decide) failure)).trans ?_
    rw [← pow_add, ← Nat.mul_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

end PolynomialSums
