module

public import PSGridScales

/-! Integer scales and the loss at each step of the grid argument. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem grid_top {u : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (hzero : u 0 ≤ n)
    (hend : n ≤ u n) :
    ∃ top < n, n ≤ u (top + 1) ∧ ∀ z ≤ top, u z ≤ n := by
  have hlast : n ≤ u (n - 1 + 1) := by rwa [Nat.sub_add_cancel hn]
  have hex : ∃ z, n ≤ u (z + 1) := ⟨n - 1, hlast⟩
  refine ⟨Nat.find hex, (Nat.find_min' hex hlast).trans_lt (by omega), Nat.find_spec hex, ?_⟩
  intro z hz
  cases z with
  | zero => exact hzero
  | succ i => exact (Nat.lt_of_not_ge (Nat.find_min hex (m := i) hz)).le

/-- Half the remaining allowance at level `z` covers four losses of size `L`. -/
private theorem grid_loss_step {d k w : ℕ} (hbudget : 2 ^ 80 * (d + 2) * w ≤ k) (z : ℕ) :
    let L := 16 * (d + 2) * (2 ^ 64 * (w / 2 ^ z))
    k - k / 2 ^ (z + 2) + 4 * L ≤ k - k / 2 ^ (z + 3) := by
  intro L
  have hpay : 4 * L ≤ k / 2 ^ (z + 3) := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos Nat.two_pos)).mpr
    calc
      4 * L * 2 ^ (z + 3) =
          (4 * 16 * 2 ^ 64 * 2 ^ 3) * (d + 2) * (w / 2 ^ z * 2 ^ z) := by
        unfold L
        rw [pow_add]
        ac_rfl
      _ ≤ 2 ^ 80 * (d + 2) * w :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (Nat.div_mul_le_self _ _)
      _ ≤ k := hbudget
  have hhalf : k / 2 ^ (z + 3) = k / 2 ^ (z + 2) / 2 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have hrem := Nat.div_le_self k (2 ^ (z + 2))
  omega

/-- The shorter list uses only half the degree, rounded down. Its width gain
covers the rank budget and the rounding of the initial cutoff. -/
private theorem grid_length {d k e w σ q m : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hk : k ≤ 8 * (k / 4)) (hσ : 2 ^ (2 * e) * σ ≤ w ^ (d / 2))
    (hwidth : 2 ^ 63 * w ≤ q ^ 2 * m) :
    2 ^ (2 * e + 13) * (2 * σ * k) ≤ k / 4 * q ^ (2 * d) * m ^ (d / 2) := by
  let j := d / 2
  have hj : 1 ≤ j := by omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
  calc
    8 * (2 ^ (2 * e + 13) * (2 * σ * k)) = k * (2 ^ 17 * (2 ^ (2 * e) * σ)) := by
      rw [pow_add, show (2 : ℕ) ^ 17 = 8 * 2 ^ 13 * 2 by decide]
      ac_rfl
    _ ≤ k * (2 ^ (63 * j) * w ^ j) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos (by omega)) hσ)
    _ = k * (2 ^ 63 * w) ^ j := by rw [mul_pow, pow_mul]
    _ ≤ k * (q ^ 2 * m) ^ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hwidth j)
    _ = k * (q ^ 2) ^ j * m ^ j := by rw [mul_pow, mul_assoc]
    _ ≤ 8 * (k / 4) * (q ^ 2) ^ d * m ^ j := Nat.mul_le_mul_right _
      (Nat.mul_le_mul hk (Nat.pow_le_pow_right (Nat.pow_pos hq) (Nat.div_le_self d 2)))
    _ = 8 * (k / 4 * q ^ (2 * d) * m ^ j) := by
      rw [pow_mul q]
      ac_rfl

/-- Geometric dimension cutoffs and dyadic entropy allowances work in every degree. -/
theorem grid_arithmetic : GridWidth → GridSizeCost → GridArithmetic := by
  intro width cost
  refine ⟨2 ^ 80, Nat.pow_pos Nat.two_pos, ?_⟩
  intro d n k e t w σ hd hk hkn hw hσ hbudget hn hshort ht
  let u := fun z : ℕ => k / 4 * (2 ^ z) ^ (2 * d)
  let K := fun z : ℕ => k - k / 2 ^ (z + 2)
  have hsmall : 32 * w ≤ k := by
    refine le_trans (Nat.mul_le_mul_right w ?_) hbudget
    exact (show 32 ≤ 2 ^ 80 by decide).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hquarter : 8 ≤ k / 4 := by omega
  have hk8 : k ≤ 8 * (k / 4) := by omega
  have hnσ : n ≤ σ * n := Nat.le_mul_of_pos_left _ hσ
  have hzero : u 0 = k / 4 := by simp [u]
  have hend : n ≤ u n := by
    calc
      n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      _ ≤ (2 ^ n) ^ (2 * d) := Nat.le_self_pow (by omega) _
      _ ≤ u n := Nat.le_mul_of_pos_left _ (by omega : 0 < k / 4)
  obtain ⟨top, htop, hcover, hlevels⟩ :=
    grid_top (hk.trans hkn) (by rw [hzero]; omega) hend
  refine ⟨top, u, K, htop, hcover, ?_, ?_, Nat.sub_le _ _, ?_⟩
  · rw [hzero]
    omega
  · change k / 2 < k - k / 4
    omega
  intro z hz
  have huz := hlevels z hz
  have hbase : k / 4 ≤ u z :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos Nat.two_pos))
  have hscale : w * ((2 ^ z) ^ 2) ^ d ≤ u z := by
    rw [← pow_mul]
    exact Nat.mul_le_mul_right _ (by omega : w ≤ k / 4)
  have hq : 1 ≤ 2 ^ z := Nat.pow_pos Nat.two_pos
  obtain ⟨hm, he, hL, hsize, htail, hwidth⟩ :=
    width d (σ * n) e t w (2 ^ z) (u z) hd hw hq (huz.trans hnσ) hscale hn ht
  refine ⟨_, (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hnσ)).trans hL,
    grid_loss_step hbudget z, ?_⟩
  have hnext : u (z + 1) = 2 ^ (2 * d) * u z := by
    unfold u
    rw [pow_succ 2 z, mul_pow]
    ac_rfl
  rw [hnext]
  have hrank : 2 * σ * k ≤ 16 * σ * u z := by
    calc
      _ ≤ 2 * σ * (8 * u z) := Nat.mul_le_mul_left _ (hk8.trans (Nat.mul_le_mul_left 8 hbase))
      _ = 16 * σ * u z := by
        rw [show (16 : ℕ) = 2 * 8 by decide]
        ac_rfl
  exact cost d n (2 * σ * k) e t (u z) _ σ hd (hquarter.trans hbase) huz hσ hrank
    hm he hsize (grid_length hd hq hk8 hshort hwidth) htail

end PolynomialSums
