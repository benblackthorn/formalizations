module

public import PSGridScales

/-! Block width and loss bounds at a single grid scale. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private lemma rounded_width {w q : ℕ} (hq : 1 ≤ q) (hsq : q ^ 2 ≤ w) :
    let m := 2 ^ 64 * (w / q)
    1 ≤ m ∧ w ≤ 2 ^ m ∧ 2 ^ 63 * w ≤ q ^ 2 * m := by
  let p := w / q
  have hqp : q ≤ p := (Nat.le_div_iff_mul_le hq).mpr (by rwa [← pow_two])
  have hp : 1 ≤ p := hq.trans hqp
  have hround : w ≤ q * (p + 1) := (Nat.lt_mul_div_succ w hq).le
  refine ⟨Nat.mul_pos (by decide) hp, ?_, ?_⟩
  · have hpow : p + 1 ≤ 2 ^ p := Nat.lt_two_pow_self
    calc
      w ≤ q * (p + 1) := hround
      _ ≤ 2 ^ p * 2 ^ p := Nat.mul_le_mul (hqp.trans Nat.lt_two_pow_self.le) hpow
      _ = 2 ^ (p + p) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 ^ 64 * p) := by
        rw [← two_mul]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right p (by decide))
  · calc
      2 ^ 63 * w ≤ 2 ^ 63 * (q ^ 2 * (2 * p)) :=
        Nat.mul_le_mul_left _ (hround.trans
          (Nat.mul_le_mul (Nat.le_pow (by decide)) (by omega)))
      _ = q ^ 2 * (2 ^ 64 * p) := by
        rw [mul_left_comm, ← mul_assoc (2 ^ 63), ← pow_succ]

private lemma width_gain {d w q u m : ℕ} (hscale : w * (q ^ 2) ^ d ≤ u)
    (hwidth : 2 ^ 63 * w ≤ q ^ 2 * m) :
    2 ^ (63 * d) * w ^ (d + 1) ≤ u * m ^ d := by
  calc
    _ = w * (2 ^ 63 * w) ^ d := by rw [pow_mul, pow_succ' w, mul_pow, mul_left_comm]
    _ ≤ w * (q ^ 2 * m) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hwidth d)
    _ = w * (q ^ 2) ^ d * m ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ u * m ^ d := Nat.mul_le_mul_right _ hscale

private lemma width_loss {d n e w m : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hwidth : w ≤ 2 ^ m) (hbudget : 2 ^ (6 * e) * n ≤ w ^ (d + 1)) :
    e ≤ 4 * d * m ∧ 4 * n * 2 ^ e ≤ 2 ^ (16 * (d + 2) * m) := by
  have hsize : n * 2 ^ e ≤ 2 ^ ((d + 1) * m) := by
    calc
      _ = 2 ^ e * n := mul_comm _ _
      _ ≤ 2 ^ (6 * e) * n :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ w ^ (d + 1) := hbudget
      _ ≤ (2 ^ m) ^ (d + 1) := Nat.pow_le_pow_left hwidth _
      _ = 2 ^ ((d + 1) * m) := by rw [← pow_mul, mul_comm]
  constructor
  · have he : e ≤ (d + 1) * m := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_mul_of_pos_left _ hn).trans hsize)
    exact he.trans (Nat.mul_le_mul_right m (by omega))
  · rw [mul_assoc]
    refine (Nat.mul_le_mul_left (2 ^ 2) hsize).trans ?_
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_assoc 16, add_mul, add_mul]
    omega

/-- The rounded block width covers both counting budgets and the loss at each scale. -/
theorem grid_width : GridWidth := by
  intro d n e t w q u hd hw hq hun hscale hn ht m
  have hwu : w ≤ u :=
    (Nat.le_mul_of_pos_right w (Nat.pow_pos (Nat.pow_pos hq))).trans hscale
  have hsq : q ^ 2 ≤ w := by
    apply (Nat.pow_le_pow_iff_left (n := d) (by omega)).mp
    apply Nat.le_of_mul_le_mul_left _ hw
    rw [← pow_succ' w]
    exact hscale.trans (hun.trans ((Nat.le_mul_of_pos_left n (Nat.pow_pos (by decide))).trans hn))
  obtain ⟨hm, hexp, hwidth⟩ := rounded_width hq hsq
  obtain ⟨he, hloss⟩ := width_loss hd (hw.trans (hwu.trans hun)) hm hexp hn
  have hgain : 2 ^ (60 * d) * w ^ (d + 1) ≤ u * m ^ d := by
    refine le_trans ?_ (width_gain hscale hwidth)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨hm, he, hloss, ?_, ?_, hwidth⟩
  · rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ hn).trans hgain
  · rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ ht).trans ?_
    rw [pow_succ' w (d + 1), mul_left_comm]
    exact Nat.mul_le_mul hwu hgain

end PolynomialSums
