module

public import BHSecantAsymptoticStatement

/-! Each gcd fibre contributes at most the modulus. Pairing small divisors
with their complements gives a square-root bound on the number of fibres. -/

public section

namespace Butson.Secant

open BHT10Inversion Filter Finset
open scoped Topology

private theorem gamma_divisors (n : ℕ) : gamma n ≤ n * n.divisors.card := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [gamma]
  have hd (i : ℕ) (_ : i ∈ range n) : n.gcd i ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n i, hn.ne'⟩
  calc
    gamma n = ∑ i ∈ range n, n.gcd i :=
      sum_congr rfl fun i _ => Nat.gcd_comm i n
    _ = ∑ d ∈ n.divisors, ∑ i ∈ range n with n.gcd i = d, d :=
      (sum_fiberwise_of_maps_to' hd id).symm
    _ ≤ ∑ _d ∈ n.divisors, n := by
      apply sum_le_sum
      intro d h
      have dvd := Nat.dvd_of_mem_divisors h
      rw [sum_const, smul_eq_mul, ← Nat.totient_div_of_dvd dvd]
      exact (Nat.mul_le_mul_right d (Nat.totient_le _)).trans_eq (Nat.div_mul_cancel dvd)
    _ = n * n.divisors.card := by rw [sum_const, smul_eq_mul, mul_comm]

private theorem count_divisors (n : ℕ) : n.divisors.card ≤ 2 * n.sqrt := by
  let s := Icc 1 n.sqrt
  have small : n.divisors ⊆ s ∪ s.image (fun i => n / i) := by
    intro d h
    have hd := Nat.pos_of_mem_divisors h
    have hdvd := Nat.dvd_of_mem_divisors h
    by_cases hsmall : d ≤ n.sqrt
    · exact mem_union_left _ (mem_Icc.mpr ⟨hd, hsmall⟩)
    have large := Nat.sqrt_lt.mp (Nat.lt_of_not_ge hsmall)
    have pair := Nat.div_mul_cancel hdvd
    have hpos : 0 < n / d :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2) hdvd) hd
    have hle : n / d ≤ d := by
      by_contra! hgt
      exact large.not_ge ((Nat.mul_le_mul_right d hgt.le).trans_eq pair)
    have hroot := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left (n / d) hle).trans_eq pair)
    refine mem_union_right _ (mem_image.mpr ⟨n / d, mem_Icc.mpr ⟨hpos, hroot⟩, ?_⟩)
    exact (congrArg (fun k => k / (n / d)) pair.symm).trans (Nat.mul_div_cancel_left d hpos)
  calc
    n.divisors.card ≤ (s ∪ s.image (fun i => n / i)).card := card_le_card small
    _ ≤ s.card + (s.image (fun i => n / i)).card := card_union_le _ _
    _ ≤ s.card + s.card := Nat.add_le_add_left card_image_le _
    _ = 2 * n.sqrt := by simp [s, Nat.card_Icc, two_mul]

private theorem divisor_bound (n : ℕ) :
    (n : ℝ) * n.divisors.card ≤ 2 * n * Real.sqrt n := by
  have root : (n.sqrt : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  have card : (n.divisors.card : ℝ) ≤ 2 * (n.sqrt : ℝ) := by
    exact_mod_cast count_divisors n
  rw [mul_comm (2 : ℝ) n, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (card.trans (mul_le_mul_of_nonneg_left root (by norm_num))) (Nat.cast_nonneg _)

/-- The two divisor bounds and the vanishing quadratic normalization of Γ. -/
theorem gamma_estimate : GammaEstimate := by
  refine ⟨fun n => ⟨gamma_divisors n, divisor_bound n⟩, ?_⟩
  have limit : Tendsto (fun n : ℕ => 2 / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit
  · exact Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have root := Real.sqrt_pos.mpr pos
  have step : (gamma n : ℝ) ≤ (n : ℝ) * n.divisors.card := by
    exact_mod_cast gamma_divisors n
  rw [div_le_div_iff₀ (pow_pos pos 2) root]
  calc
    _ ≤ 2 * (n : ℝ) * Real.sqrt n * Real.sqrt n :=
      mul_le_mul_of_nonneg_right (step.trans (divisor_bound n)) root.le
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt pos.le, mul_assoc, sq]

end Butson.Secant
