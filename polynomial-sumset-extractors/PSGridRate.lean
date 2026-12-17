module

public import PolynomialSums
import PSRare

/-! Integer rank scales and simultaneous rank bounds for grid extraction. -/

public section
noncomputable section
namespace PolynomialSums

/-- Padding both factors with zeros gives the bias and agreement tests at every smaller rank. -/
theorem robust_mono {n D k b r s : ℕ} {g : V n → V n → F} {f : Coeff n D}
    (h : r ≤ s) (p : RobustSumTest k b s g f) : RobustSumTest k b r g f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  intro U W
  have pad (u v : V r) :
      Fin.append u (0 : V d) ⬝ᵥ Fin.append v (0 : V d) = u ⬝ᵥ v := by
    simp [dotProduct, Fin.sum_univ_add]
  simpa only [pad] using p (fun x => Fin.append (U x) (0 : V d))
    (fun y => Fin.append (W y) (0 : V d))

private theorem short_width {j b n w : ℕ} (hj : 4 ≤ j) (hw : 1 ≤ w) (hwn : w ≤ n)
    (hsize : 2 ^ (6 * b) * n ≤ w ^ (j - 1)) : 2 ^ (2 * b) ≤ w ^ ((j - 2) / 2) := by
  have hcube : 2 ^ (6 * b) ≤ w ^ (j - 2) := by
    apply Nat.le_of_mul_le_mul_right _ hw
    rw [← pow_succ, show j - 2 + 1 = j - 1 by omega]
    exact (Nat.mul_le_mul_left _ hwn).trans hsize
  apply (Nat.pow_le_pow_iff_left (n := 3) (by decide)).mp
  rw [← Nat.pow_mul, ← Nat.pow_mul, show 2 * b * 3 = 6 * b by omega]
  exact hcube.trans (Nat.pow_le_pow_right hw (by omega))

/-- The two integer rank scales give simultaneous tests with failure exponent at least n. -/
theorem grid_rate_of_extraction : GridExtraction → GridRate := by
  rintro ⟨C, hC, extract⟩
  refine ⟨C, hC, ?_⟩
  intro j D n k b hj hjD hk hkn hb w hsize s t
  have hden : 1 ≤ 2 ^ (6 * b) * n := Nat.mul_pos (Nat.pow_pos Nat.two_pos) (hk.trans hkn)
  have hw : 1 ≤ w := by
    apply (Nat.pow_le_pow_iff_left (n := j - 1) (by omega)).mp
    rw [one_pow]
    exact hden.trans hsize
  have hwn : w ≤ n := (Nat.div_le_self _ _).trans hkn
  have hs : 1 ≤ s := le_min (Nat.div_pos hsize hden)
    (Nat.div_pos (short_width hj hw hwn hsize) (Nat.pow_pos Nat.two_pos))
  have ht : n ≤ t := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos Nat.two_pos)).mpr
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right n (Nat.pow_le_pow_right Nat.two_pos (by omega))).trans
      (hsize.trans (Nat.pow_le_pow_right hw (Nat.sub_le _ _)))
  have hlong : 2 ^ (6 * b) * (s * n) ≤ w ^ (j - 1) := by
    rw [Nat.mul_comm s n, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (min_le_left _ _)).trans (Nat.mul_div_le _ _)
  have hshort : 2 ^ (2 * b) * s ≤ w ^ ((j - 2) / 2) :=
    (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _)
  refine ⟨hs, ht, ?_⟩
  intro g
  have tail := extract j D n k b t w s hj hjD hk hkn hb hw hs (Nat.mul_div_le _ _)
    hlong hshort (Nat.mul_div_le _ _) g
  refine rare_of_imp tail ?_ le_rfl
  intro f hfail p
  exact hfail fun r hr => robust_mono hr p

end PolynomialSums
