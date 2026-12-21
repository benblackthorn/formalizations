module

-- Extract from Approximate Duality, abridged for this project. See PROVENANCE.md.

public import ADProduct
public import ADFourier
import ADCount

/-! # Tensor amplification and the rate for repeated sums

The last part of Section 8 (`thm:rate`). Given the spectrum count of Lemma `lem:spec`, the
counting estimate turns it into a bound on the `t`-th moment of the Fourier coefficients of
the sum law, and the inversion estimate turns that into a bound on each point mass of the
repeated sum, `P^{*t}(z) ≤ 2^{-M_s + 8 C M_s 2^{-t/(2CQ)} + 3}` with `Q = q^C s`.

The extra three bits are removed by independent products. On `G^N`, with the list of product
laws, the minimum `M_s` is exactly `N M_s` (`isLeast_piLaw`), and the repeated sum at the
diagonal point `(z, …, z)` has mass `P^{*t}(z)^N`. Taking `N`-th roots and letting `N` grow
removes the constant. Short repetitions are trivial for a large enough final exponent, and
the remaining two assertions are `repetition_order` and `repetition_upper`. -/

public section
noncomputable section

namespace ApproximateDuality

open scoped BigOperators
open Classical

section Tensor

variable {G : Type} [Fintype G] [AddCommGroup G]

omit [AddCommGroup G] in
/-- Two laws with the same mass function are equal. -/
private theorem law_ext {L₁ L₂ : Law G} (h : L₁.mass = L₂.mass) : L₁ = L₂ := by
  cases L₁
  cases L₂
  cases h
  rfl

/-- The law of the sum of independent product draws is the product over coordinates of the
law of the sum. -/
theorem sumMass_piLaw {k : ℕ} (p : Fin k → Law G) (N : ℕ) (w : Fin N → G) :
    sumMass (fun i => piLaw (p i) N) w = ∏ j, sumMass p (w j) := by
  unfold sumMass
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm fun (_ : Fin k) (_ : Fin N) => G) _ _ fun xs => ?_
  simp only [Equiv.piComm_apply, Function.swap, piLaw_mass]
  by_cases h : ∑ i, xs i = w
  · have hj : ∀ j, ∑ i, xs i j = w j := fun j => by rw [← h, Finset.sum_apply]
    rw [ite_eq_left h, Finset.prod_comm]
    exact Finset.prod_congr rfl fun j _ => (ite_eq_left (hj j)).symm
  · obtain ⟨j, hj⟩ := not_forall.mp fun hall : ∀ j, ∑ i, xs i j = w j =>
      h (funext fun j => by rw [Finset.sum_apply]; exact hall j)
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)]

/-- **Tensoring point masses.** The `t`-fold repetition of the list of product laws on `G^N`
has, at each tuple, the product of the masses of the `t`-fold repetition on `G` at the
coordinates. -/
theorem repeatedMass_piLaw {k : ℕ} (p : Fin k → Law G) (N t : ℕ) (w : Fin N → G) :
    repeatedMass (fun i => piLaw (p i) N) t w = ∏ j, repeatedMass p t (w j) := by
  have hlaw : sumLaw (fun i => piLaw (p i) N) = piLaw (sumLaw p) N :=
    law_ext (funext fun x => by simp only [sumLaw_mass, piLaw_mass, sumMass_piLaw])
  rw [repeatedMass_eq, hlaw]
  refine (sumMass_piLaw (fun _ : Fin t => sumLaw p) N w).trans ?_
  simp only [repeatedMass_eq]

/-- Each point mass of a repeated sum is at most one. -/
theorem repeatedMass_le_one {k : ℕ} (p : Fin k → Law G) (t : ℕ) (z : G) :
    repeatedMass p t z ≤ 1 := by
  rw [repeatedMass_eq]
  calc sumMass (fun _ : Fin t => sumLaw p) z ≤ ∑ y, sumMass (fun _ : Fin t => sumLaw p) y :=
        Finset.single_le_sum (fun y _ => sumMass_nonneg _ y) (Finset.mem_univ z)
    _ = 1 := sumMass_total _

end Tensor

/-- **Amplification.** If `m ^ N ≤ c x ^ N` for every `N`, then `m ≤ x`. -/
theorem le_of_forall_pow_le_mul_pow {m x c : ℝ} (hx : 0 < x)
    (h : ∀ N : ℕ, m ^ N ≤ c * x ^ N) : m ≤ x := by
  by_contra hmx
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt c ((one_lt_div hx).mpr (not_le.mp hmx))
  rw [div_pow, lt_div_iff₀ (pow_pos hx N)] at hN
  linarith [h N]

/-- The exponent `8C + log₂(8C)` absorbs the factor `8C` for every `q ≥ 2`. -/
theorem tensor_exponent {C : ℝ} (hC : 1 ≤ C) {q : ℝ} (hq : 2 ≤ q) :
    8 * C * q ^ C ≤ q ^ (8 * C + bits (8 * C)) := by
  have hq0 : 0 < q := by linarith
  have hb : 0 ≤ bits (8 * C) := bits_nonneg (by linarith)
  rw [Real.rpow_add hq0]
  have h1 : q ^ C ≤ q ^ (8 * C) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : 8 * C ≤ q ^ bits (8 * C) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) hq hb
    rwa [rpow_bits (by linarith)] at h
  calc 8 * C * q ^ C = q ^ C * (8 * C) := by ring
    _ ≤ q ^ (8 * C) * q ^ bits (8 * C) :=
        mul_le_mul h1 h2 (by linarith) (Real.rpow_nonneg hq0.le _)

/-- **From the spectrum count to a point bound.** With the inversion estimate and the
counting estimate, the spectrum bound `spectrumAt C` gives, for a lower bound
`M ≥ 0` on the cost at `s` and `t ≥ 8 C q^C s` repetitions,
`P^{*t}(z) ≤ 2^{-M + 8 C M 2^{-t/(2 C q^C s)} + 3}` at every point. -/
theorem repeatedMass_le_of_spectrum
    {C : ℝ} (hC : 1 ≤ C) (hsp : spectrumAt C) {q : ℕ} (hq : 2 ≤ q)
    {F : Type} [Fintype F] [AddCommGroup F] (kill : ∀ x : F, q • x = 0)
    {k : ℕ} (hk : 1 ≤ k) (p : Fin k → Law F) {s M : ℝ} (hs : 1 ≤ s) (hM0 : 0 ≤ M)
    (hM : ∀ H, M ≤ costM p s H) {t : ℕ} (ht : 8 * C * ((q : ℝ) ^ C * s) ≤ t) (z : F) :
    repeatedMass p t z ≤
      (2 : ℝ) ^ (-M + 8 * C * M * (2 : ℝ) ^ (-(t : ℝ) / (2 * C * ((q : ℝ) ^ C * s))) + 3) := by
  obtain ⟨D, _, _, e, he⟩ := exists_perfect F
  have hq0 : (0 : ℝ) < q := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hQ : 0 < (q : ℝ) ^ C * s := mul_pos (Real.rpow_pos_of_pos hq0 C) (by linarith)
  have hf1 : ∀ y, ‖weightedCoeff e (sumLaw p) (fun _ => 1) y‖ ≤ 1 := by
    intro y
    unfold weightedCoeff
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [← (sumLaw p).total]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_one, norm_mul, he.norm_eq, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ((sumLaw p).nonneg x)]
  have hsum := sum_of_count (fun y => ‖weightedCoeff e (sumLaw p) (fun _ => 1) y‖)
    (fun y => norm_nonneg _) hf1 (bits (Fintype.card F) - M) M ((q : ℝ) ^ C * s) C t hM0 hQ hC
    ht fun u hu S hS => hsp q hq F D kill e he k hk p s M hs hM0 hM (fun _ => 1)
      (fun _ => by simp) u hu S hS
  have hz := (fourier_majorant he p t z).trans hsum
  have hcard : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [show bits (Fintype.card F) - M +
      8 * C * M * (2 : ℝ) ^ (-(t : ℝ) / (2 * C * ((q : ℝ) ^ C * s))) + 3 =
      bits (Fintype.card F) +
        (-M + 8 * C * M * (2 : ℝ) ^ (-(t : ℝ) / (2 * C * ((q : ℝ) ^ C * s))) + 3) by ring,
    Real.rpow_add two_pos, rpow_bits hcard] at hz
  exact le_of_mul_le_mul_left hz hcard

/-- The spectrum bound and the product argument give the rate for repeated sums.
The diagonal point on independent products removes the three bits lost by the
finite counting estimate. -/
theorem repetition_of_spectrum
    (hs : ∃ C : ℝ, 1 ≤ C ∧ spectrumAt C) : repetition := by
  obtain ⟨C, hC, hsp⟩ := hs
  have hb : 0 ≤ bits (8 * C) := bits_nonneg (by linarith)
  refine ⟨8 * C + bits (8 * C), by linarith, ?_⟩
  intro q k t hq hk _ F _ _ kill p s hs1
  dsimp only
  refine ⟨?_, repetition_order p t, fun B => repetition_upper p t B⟩
  obtain ⟨M, hmin⟩ := exists_isLeast_cost p s
  obtain ⟨B, hB⟩ := hmin.1
  refine ⟨B, fun z => ?_⟩
  have hBM : logSize B + s * ∑ i, collision (p i) B = M := hB
  rw [hBM]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hs0 : 0 < s := by linarith
  have hM0 : 0 ≤ M := by
    rw [← hBM]
    exact add_nonneg (logSize_nonneg B)
      (mul_nonneg hs0.le (Finset.sum_nonneg fun i _ => collision_nonneg (p i) B))
  have hCq : 0 < C * ((q : ℝ) ^ C * s) := by positivity
  have hQQ : 8 * C * ((q : ℝ) ^ C * s) ≤ (q : ℝ) ^ (8 * C + bits (8 * C)) * s := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (tensor_exponent hC hq2) hs0.le
  have hQ' : 0 < (q : ℝ) ^ (8 * C + bits (8 * C)) * s := by positivity
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hZ0 : 0 ≤ (2 : ℝ) ^ (-(t : ℝ) / ((q : ℝ) ^ (8 * C + bits (8 * C)) * s)) :=
    Real.rpow_nonneg zero_le_two _
  by_cases ht8 : 8 * C * ((q : ℝ) ^ C * s) ≤ t
  · -- Long repetitions: amplify the point bound on independent products.
    have hamp : repeatedMass p t z ≤
        (2 : ℝ) ^ (-M + 8 * C * M * (2 : ℝ) ^ (-(t : ℝ) / (2 * C * ((q : ℝ) ^ C * s)))) := by
      refine le_of_forall_pow_le_mul_pow (c := (2 : ℝ) ^ (3 : ℝ))
        (Real.rpow_pos_of_pos two_pos _) fun N => ?_
      have killN : ∀ x : Fin N → F, q • x = 0 := fun x => funext fun i => by simp [kill]
      have hminN := isLeast_piLaw p hs0.le hmin N
      have h1 := repeatedMass_le_of_spectrum hC hsp hq killN hk
        (fun i => piLaw (p i) N) hs1 (mul_nonneg (Nat.cast_nonneg N) hM0)
        (fun H => hminN.2 ⟨H, rfl⟩) ht8 (fun _ => z)
      simp only [repeatedMass_piLaw, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] at h1
      refine h1.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      congr 1
      ring
    refine hamp.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have hY : (2 : ℝ) ^ (-(t : ℝ) / (2 * C * ((q : ℝ) ^ C * s))) ≤
        (2 : ℝ) ^ (-(t : ℝ) / ((q : ℝ) ^ (8 * C + bits (8 * C)) * s)) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left ht0 (by positivity) (by linarith)
    have h8 : 8 * C * (2 : ℝ) ^ (-(t : ℝ) / (2 * C * ((q : ℝ) ^ C * s))) ≤
        (8 * C + bits (8 * C)) *
          (2 : ℝ) ^ (-(t : ℝ) / ((q : ℝ) ^ (8 * C + bits (8 * C)) * s)) :=
      mul_le_mul (by linarith) hY (Real.rpow_nonneg zero_le_two _) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h8 hM0]
  · -- Short repetitions: the coefficient is negative and the bound is trivial.
    have hfrac : (t : ℝ) / ((q : ℝ) ^ (8 * C + bits (8 * C)) * s) ≤ 1 := by
      rw [div_le_one hQ']
      linarith [not_le.mp ht8]
    have hhalf : (2 : ℝ) ^ (-(1 : ℝ)) ≤
        (2 : ℝ) ^ (-(t : ℝ) / ((q : ℝ) ^ (8 * C + bits (8 * C)) * s)) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      rw [neg_div, neg_le_neg_iff]
      exact hfrac
    rw [Real.rpow_neg_one] at hhalf
    have h8 : 8 * (2 : ℝ) ^ (-(t : ℝ) / ((q : ℝ) ^ (8 * C + bits (8 * C)) * s)) ≤
        (8 * C + bits (8 * C)) *
          (2 : ℝ) ^ (-(t : ℝ) / ((q : ℝ) ^ (8 * C + bits (8 * C)) * s)) :=
      mul_le_mul_of_nonneg_right (by linarith) hZ0
    have hW : 1 ≤ (8 * C + bits (8 * C)) *
        (2 : ℝ) ^ (-(t : ℝ) / ((q : ℝ) ^ (8 * C + bits (8 * C)) * s)) := by
      linarith
    refine (repeatedMass_le_one p t z).trans (Real.one_le_rpow one_le_two ?_)
    nlinarith [mul_nonneg (sub_nonneg.mpr hW) hM0]

end ApproximateDuality
