module

public import ApproximateDuality
import ADResults
import ADAccuracy
import ADBit

/-! # Proofs: mixing, repetition, products and one bit

Each statement of `ApproximateDuality` is proved from the corresponding Lean result:
`mixing_lower`, `repetition_order` and `repetition_upper` (unconditional, from the termwise
collision bound), `accuracy_of_repetition` with `repetition_holds`,
`one_bit` for the Bernoulli bit, and `iInf_piLaw` for products. The lemmas here pass between
pointwise bounds on the atoms of `P^{*t}` and bounds on `H_∞ = -log max_z P^{*t}(z)`, and between
least test costs and the infimum `M_s`. -/

public section
noncomputable section

namespace ApproximateDuality.Growth

open scoped BigOperators

section MinEntropy

variable {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ}

/-- The largest atom of a repeated sum is positive. -/
private theorem iSup_repeatedMass_pos (p : Fin k → Law G) (t : ℕ) :
    0 < ⨆ z, repeatedMass p t z := by
  obtain ⟨z, hz⟩ := repetition_order p t
  exact (Real.rpow_pos_of_pos two_pos _).trans_le
    (hz.trans (le_ciSup (Set.finite_range _).bddAbove z))

/-- A bound `2^{-h}` on every atom of `P^{*t}` gives `H_∞(P^{*t}) ≥ h`. -/
private theorem le_neg_bits_iSup {p : Fin k → Law G} {t : ℕ} {h : ℝ}
    (hb : ∀ z, repeatedMass p t z ≤ (2 : ℝ) ^ (-h)) : h ≤ -bits (⨆ z, repeatedMass p t z) := by
  have hle := bits_le_bits (iSup_repeatedMass_pos p t) (ciSup_le hb)
  rw [bits_rpow_two] at hle
  linarith

/-- `H_∞(P^{*t}) ≥ h` bounds every atom of `P^{*t}` by `2^{-h}`. -/
private theorem le_two_rpow_of_le_neg_bits {p : Fin k → Law G} {t : ℕ} {h : ℝ}
    (hh : h ≤ -bits (⨆ z, repeatedMass p t z)) (z : G) :
    repeatedMass p t z ≤ (2 : ℝ) ^ (-h) := by
  have hpos := iSup_repeatedMass_pos p t
  calc repeatedMass p t z ≤ ⨆ z, repeatedMass p t z :=
        le_ciSup (Set.finite_range _).bddAbove z
    _ = (2 : ℝ) ^ bits (⨆ z, repeatedMass p t z) := (rpow_bits hpos).symm
    _ ≤ (2 : ℝ) ^ (-h) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

end MinEntropy

/-- **Theorem 1.4, lower estimate.** -/
theorem mixLower_verified : mixLower := by
  intro G _ _ t p B
  exact mixing_lower p B

/-- **Theorem 1.5, `H_∞(P^{*t}) ≤ H₂(P^{*t})`.** Some atom has mass at least `2^{-H₂}`. -/
theorem rateOrder_verified : rateOrder := by
  intro G _ _ k p t
  obtain ⟨z, hz⟩ := repetition_order p t
  have hS := sum_sq_repeatedMass_pos p t
  rw [neg_neg, rpow_bits hS] at hz
  have hle := bits_le_bits hS (hz.trans (le_ciSup (Set.finite_range _).bddAbove z))
  exact neg_le_neg hle

/-- **Theorem 1.5, `H₂(P^{*t}) ≤ M_t`.** The collision entropy is below every test cost. -/
theorem rateUpper_verified : rateUpper := by
  intro G _ _ k p t
  exact le_ciInf fun B => repetition_upper p t B

/-- **Accuracy.** Theorem 1.5 with `ε ≤ 1` gives a subgroup whose cost bounds
every atom; its cost is at least `M_s`. The length condition forces `t ≥ 1`. -/
theorem accuracy_verified : accuracy := by
  obtain ⟨C, hC, h⟩ := accuracy_of_repetition repetition_holds
  refine ⟨C, hC, ?_⟩
  intro q k t hq hk F _ _ kill p s ε hs hε hε1 hlen
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hqC : 1 ≤ (q : ℝ) ^ C := Real.one_le_rpow hq1 (by linarith)
  have hb : 1 ≤ bits (2 / ε) := one_le_bits (by rw [le_div_iff₀ hε]; linarith)
  have hqs : 1 ≤ (q : ℝ) ^ C * s := by nlinarith
  have ht1 : 1 ≤ t := by
    have h1 : (1 : ℝ) ≤ t := le_trans (by nlinarith) hlen
    exact_mod_cast h1
  obtain ⟨B, hB⟩ := h q k t hq hk ht1 F kill p s ε hs hε hε1.le hlen
  refine le_neg_bits_iSup fun z => (hB z).trans
    (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_))
  exact mul_le_mul_of_nonneg_left (ciInf_le (Set.finite_range _).bddBelow B) (by linarith)

/-- `e^{-3/4} < 1/2`, since `e^{3/4} ≥ 1 + 3/4 + 9/32 > 2`. -/
private theorem exp_neg_three_quarters_lt : Real.exp (-3 / 4) < 1 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hmul : Real.exp (-3 / 4) * Real.exp (3 / 4) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hpos := Real.exp_pos (-3 / 4)
  nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr h)]

/-- For `s ≥ 2`, `(1 - 1/s + 1/(2s²))^s ≤ e^{-(1 - 1/(2s))} ≤ e^{-3/4}`, using `1 - y ≤ e^{-y}`. -/
private theorem bit_collision_le {s : ℝ} (hs : 2 ≤ s) :
    (1 - 1 / s + 1 / (2 * s ^ 2)) ^ s ≤ Real.exp (-3 / 4) := by
  have hs0 : 0 < s := by linarith
  have hinv : 1 / s ≤ 1 / 2 := by
    rw [div_le_iff₀ hs0]
    linarith
  have hsq : 0 ≤ 1 / (2 * s ^ 2) := by positivity
  have hquarter : 1 / (2 * s) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  set y := 1 / s - 1 / (2 * s ^ 2) with hy
  have hw : 1 - 1 / s + 1 / (2 * s ^ 2) = 1 - y := by
    rw [hy]
    ring
  have hys : -y * s = -1 + 1 / (2 * s) := by
    rw [hy]
    field_simp
    ring
  rw [hw]
  calc (1 - y) ^ s ≤ Real.exp (-y) ^ s :=
        Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp (-y)]) hs0.le
    _ = Real.exp (-y * s) := (Real.exp_mul _ _).symm
    _ ≤ Real.exp (-3 / 4) := Real.exp_le_exp.mpr (by linarith)

/-- **One bit.** From `one_bit`: `M_s = 1`, the bias `(1 - 1/s)^t`, zero as the most likely
value with min-entropy `1 - log(1 + (1 - 1/s)^t)`, and the necessary number of repetitions;
from `bit_rate`: `1/s ≤ -log(1 - 1/s) ≤ 2/s`. -/
theorem oneBit_verified : oneBit := by
  intro s hs p hp
  obtain ⟨hmin, hall⟩ := one_bit hs p hp
  have hM : (⨅ B : AddSubgroup (ZMod 2), (logSize B + s * ∑ i, collision (p i) B)) = 1 := by
    rw [← sInf_range]
    exact hmin.csInf_eq
  obtain ⟨hrate1, hrate2⟩ := bit_rate hs
  refine ⟨hM, bit_collision_le hs, exp_neg_three_quarters_lt, hrate1, hrate2, fun t => ?_⟩
  obtain ⟨-, hbias, hmode, hent, hrep⟩ := hall t
  have hsup : (⨆ z, repeatedMass p t z) = repeatedMass p t 0 :=
    le_antisymm (ciSup_le hmode) (le_ciSup (Set.finite_range _).bddAbove 0)
  refine ⟨hbias, ?_, fun ε hε hent' => hrep ε hε fun z => ?_⟩
  · rw [hM, hsup, hent]
    ring
  · rw [hM] at hent'
    exact le_two_rpow_of_le_neg_bits hent' z

/-- **Products.** The list of product laws is `piLaw`, whose minimum is `N M_s` by
`iInf_piLaw`. -/
theorem products_verified : products := by
  intro G _ _ k p s hs N P hP
  have hPi : P = fun i => piLaw (p i) N :=
    funext fun i => Tuple.law_ext fun x => by rw [hP, piLaw_mass]
  subst hPi
  exact iInf_piLaw p (by linarith) N

end ApproximateDuality.Growth
