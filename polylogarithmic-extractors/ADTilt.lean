module

-- Extract from Approximate Duality, abridged for this project. See PROVENANCE.md.

public import ADRate
import ADGrowth

/-! # The tilted law in the relative estimate (Section 8.1)

The contraction step in the proof of Lemma `lem:rel`. For the Fourier coefficients
`φ(y) = E_{x∼P} y(x)` of a law `P`, put `N_j = ∑_y |φ(y)|^{2j}` and tilt the dual group by
the law `T` with masses `|φ(y)|^{2R} / N_R`, `R = 2a + 1`. The coset bound makes every
quotient of `T` costly, Lemma `lem:nine` on the dual group with `s = 8` gives
`H₂(aT) ≥ 7.2 log N_R`, and the even moment with signed sums compares this with `log N_1`.
Jensen's inequality for negative moments is replaced by the tangent-line inequality at the
mean `E_T |φ|²`. All logarithms are in bits. -/

public section
noncomputable section

namespace ApproximateDuality

open scoped BigOperators ComplexConjugate
open Classical

/-- The tangent-line (weighted arithmetic–geometric mean) inequality for natural powers:
`(n + 1) xⁿ y ≤ n xⁿ⁺¹ + yⁿ⁺¹` for `x, y ≥ 0`. -/
theorem pow_tangent_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (n + 1) * x ^ n * y ≤ n * x ^ (n + 1) + y ^ (n + 1) := by
  rcases hx.eq_or_lt with rfl | hx
  · cases n with
    | zero => simp
    | succ m => simp; positivity
  · obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ y = t * x :=
      ⟨y / x, div_nonneg hy hx.le, (div_mul_cancel₀ y hx.ne').symm⟩
    have hb := one_add_mul_le_pow (a := t - 1) (by linarith) (n + 1)
    rw [add_sub_cancel] at hb
    have hX := pow_pos hx (n + 1)
    have h1 : (n + 1) * x ^ n * (t * x) = (n + 1) * t * x ^ (n + 1) := by ring
    rw [h1, mul_pow]
    push_cast at hb
    nlinarith

/-- Log-convexity of moments in the form used for the tilted law: with the tilted mean
`μ = ∑ gⁿ⁺² / ∑ gⁿ⁺¹` one has `∑ gⁿ⁺¹ ≤ μⁿ ∑ g`. This replaces Jensen's inequality for the
negative moment of the tilted law. -/
theorem moment_le_tilt {ι : Type} [Fintype ι] (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) (n : ℕ)
    (hpos : 0 < ∑ i, g i ^ (n + 1)) :
    ∑ i, g i ^ (n + 1) ≤ ((∑ i, g i ^ (n + 2)) / ∑ i, g i ^ (n + 1)) ^ n * ∑ i, g i := by
  set A := ∑ i, g i ^ (n + 1) with hA
  set m := ∑ i, g i ^ (n + 2) with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => pow_nonneg (hg i) _
  have hmpos : 0 < m := by
    rcases hm0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => pow_nonneg (hg i) (n + 2)).1 h.symm
      have hA0 : A = 0 := Finset.sum_eq_zero fun i hi => by
        rw [(pow_eq_zero_iff (n := n + 2) (by omega)).1 (hz i hi), zero_pow (by omega)]
      linarith
  set μ := m / A with hμ
  have hμpos : 0 < μ := div_pos hmpos hpos
  have hpt : ∀ i, (n + 1) * μ * g i ^ (n + 1) ≤ n * g i ^ (n + 2) + μ ^ (n + 1) * g i := by
    intro i
    have h := mul_le_mul_of_nonneg_right (pow_tangent_le (hg i) hμpos.le n) (hg i)
    calc (n + 1) * μ * g i ^ (n + 1) = (n + 1) * g i ^ n * μ * g i := by ring
      _ ≤ (n * g i ^ (n + 1) + μ ^ (n + 1)) * g i := h
      _ = _ := by ring
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hμA : μ * A = m := div_mul_cancel₀ m hpos.ne'
  have e1 : (n + 1) * μ * A = (n + 1) * m := by rw [mul_assoc, hμA]
  have e2 : μ ^ (n + 1) * ∑ i, g i = μ * (μ ^ n * ∑ i, g i) := by ring
  have h2 : μ * A ≤ μ * (μ ^ n * ∑ i, g i) := by
    rw [hμA]
    linarith
  exact le_of_mul_le_mul_left h2 hμpos

/-- The law on a finite type with masses proportional to nonnegative weights. -/
@[expose] def tiltLaw {D : Type} [Fintype D] (w : D → ℝ) (hw : ∀ y, 0 ≤ w y)
    (hpos : 0 < ∑ y, w y) : Law D where
  mass y := w y * (∑ z, w z)⁻¹
  nonneg y := mul_nonneg (hw y) (inv_nonneg.2 hpos.le)
  total := by rw [← Finset.sum_mul, mul_inv_cancel₀ hpos.ne']

section Coefficients

variable {G D : Type} [Fintype G] [AddCommGroup G] [AddCommGroup D] {e : G → D → ℂ}

/-- The unweighted coefficients `φ(y) = E_P y(x)` have modulus at most one. -/
theorem norm_weightedCoeff_one_le (he : perfect e) (p : Law G) (y : D) :
    ‖weightedCoeff e p (fun _ => 1) y‖ ≤ 1 := by
  unfold weightedCoeff
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  rw [← p.total]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg x), he.norm_eq,
    norm_one, mul_one, mul_one]

/-- The trivial character has coefficient one. -/
theorem weightedCoeff_one_zero (he : perfect e) (p : Law G) :
    weightedCoeff e p (fun _ => 1) 0 = 1 := by
  unfold weightedCoeff
  simp only [he.zero_right, mul_one]
  exact_mod_cast p.total

end Coefficients

/-- The contraction step of Lemma `lem:rel` for a single tilted law. Let
`φ(y) = E_{x∼P} y(x)` and `N_j = ∑_y |φ(y)|^{2j}`. If every coset `y + V` of the dual group
carries `∑_{y+V} |φ|² ≤ 2^{ℓ(V)/10}`, and `a` is even with `a ≥ 8 q^C` for the exponent `C`
of Lemma `lem:nine`, then `log N_{2a+1} ≤ (log N_1) / 4`. The proof tilts the dual group by
`T ∝ |φ|^{2(2a+1)}`, applies Lemma `lem:nine` to `T` with `s = 8`, bounds the tilted mean of
`|φ|²` below by the tangent-line inequality and above by the even moment with signed sums. -/
theorem tilt_deficit {C : ℝ} (h9 : nineAt C)
    {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]
    {q : ℕ} (hq : 2 ≤ q) (kill : ∀ x : G, q • x = 0)
    {e : G → D → ℂ} (he : perfect e) (p : Law G) {a : ℕ}
    (ha : 0 < a) (hev : Even a) (hlen : (q : ℝ) ^ C * 8 ≤ a)
    (hcos : ∀ (V : AddSubgroup D) (y : D),
      (∑ w, if w - y ∈ V then ‖weightedCoeff e p (fun _ => 1) w‖ ^ 2 else 0) ≤
        (2 : ℝ) ^ (logSize V / 10)) :
    let f := fun y => ‖weightedCoeff e p (fun _ => 1) y‖
    bits (∑ y, (f y ^ (2*a+1)) ^ 2) ≤ bits (∑ y, f y ^ 2) / 4 := by
  intro f
  obtain ⟨k, rfl⟩ := hev
  have hf0 : ∀ y, 0 ≤ f y := fun y => norm_nonneg _
  have hf1 : ∀ y, f y ≤ 1 := fun y => norm_weightedCoeff_one_le he p y
  have hfz : f 0 = 1 := by simp only [f, weightedCoeff_one_zero he p, norm_one]
  -- the weights of the tilted law and the two moments `N_1` and `N_R`
  set w : D → ℝ := fun y => (f y ^ (2 * (k + k) + 1)) ^ 2 with hw
  have hw0 : ∀ y, 0 ≤ w y := fun y => sq_nonneg _
  have hN1 : 1 ≤ ∑ y, f y ^ 2 := by
    have := Finset.single_le_sum (fun y _ => sq_nonneg (f y)) (Finset.mem_univ (0 : D))
    rwa [hfz, one_pow] at this
  have hNR : 1 ≤ ∑ y, w y := by
    have := Finset.single_le_sum (fun y _ => hw0 y) (Finset.mem_univ (0 : D))
    simpa [hw, hfz] using this
  have hNRpos : 0 < ∑ y, w y := by linarith
  have hN1pos : 0 < ∑ y, f y ^ 2 := by linarith
  set N1 := ∑ y, f y ^ 2 with hN1def
  set NR := ∑ y, w y with hNRdef
  let T := tiltLaw w hw0 hNRpos
  have hT : ∀ y, T.mass y = w y * NR⁻¹ := fun y => rfl
  -- every quotient of `T` is costly: `ℓ(V) + 8 H₂(T mod V) ≥ 8 log N_R`
  have hcost : ∀ B : AddSubgroup D, 8 * bits NR ≤ costM (fun _ : Fin 1 => T) 8 B := by
    intro B
    have hr : ∀ x, cosetMass T B x ≤ (2 : ℝ) ^ (logSize B / 10) * NR⁻¹ := by
      intro x
      calc cosetMass T B x = ∑ z, if z - x ∈ B then w z * NR⁻¹ else 0 := rfl
        _ ≤ ∑ z, if z - x ∈ B then f z ^ 2 * NR⁻¹ else 0 :=
          Finset.sum_le_sum fun z _ => by
            split_ifs
            · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg (hf0 z) _)
                (pow_le_of_le_one (hf0 z) (hf1 z) (by omega)) 2) (inv_nonneg.2 hNRpos.le)
            · exact le_rfl
        _ = (∑ z, if z - x ∈ B then f z ^ 2 else 0) * NR⁻¹ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
        _ ≤ (2 : ℝ) ^ (logSize B / 10) * NR⁻¹ :=
          mul_le_mul_of_nonneg_right (hcos B x) (inv_nonneg.2 hNRpos.le)
    have hc := collision_of_atom_bound T B _ hr
    rw [bits_mul (Real.rpow_pos_of_pos two_pos _).ne' (inv_ne_zero hNRpos.ne'), bits_rpow_two,
      bits_inv] at hc
    have hl := logSize_nonneg B
    rw [costM, Fintype.sum_unique]
    linarith
  -- Lemma `lem:nine` on the dual group with `s = 8`: `H₂(aT) ≥ 7.2 log N_R`
  have hnine := h9 q hq D (he.nsmul_eq_zero kill) 1 le_rfl (fun _ => T) 8 (8 * bits NR)
    (by norm_num) hcost (k + k) hlen
  have hrm : repeatedMass (fun _ : Fin 1 => T) (k + k) = sumMass (fun _ : Fin (k + k) => T) := by
    funext z
    simp only [repeatedMass, sumMass_fin_one]
    rfl
  rw [repeatedCollision, hrm] at hnine
  set c := ∑ z, sumMass (fun _ : Fin (k + k) => T) z ^ 2 with hcdef
  have hcpos : 0 < c := by
    have h := sum_sq_mass_pos (sumLaw (fun _ : Fin (k + k) => T))
    simpa only [sumLaw_mass] using h
  -- the tilted mean `μ = E_T |φ|²`, written through the aligned weights `b`
  set μ := ∑ y, T.mass y * f y ^ 2 with hμdef
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun y _ => mul_nonneg (T.nonneg y) (sq_nonneg _)
  have hfe : ∀ z, f z = ‖∑ y, (p.mass y : ℂ) * e y z‖ := fun z => by
    simp only [f, weightedCoeff, mul_one]
  let b : D → ℂ := fun y => (T.mass y : ℂ) * conj (weightedCoeff e p (fun _ => 1) y)
  have hb : ∀ y, ‖b y‖ ≤ T.mass y := fun y => by
    simp only [b, norm_mul, Complex.norm_real, Real.norm_of_nonneg (T.nonneg y),
      Complex.norm_conj]
    exact mul_le_of_le_one_right (T.nonneg y) (hf1 y)
  have hμC : (μ : ℂ) = ∑ g, (p.mass g : ℂ) * ∑ d, b d * e g d := by
    have h1 : ∀ d, ((T.mass d * f d ^ 2 : ℝ) : ℂ) = ∑ g, (p.mass g : ℂ) * (b d * e g d) := by
      intro d
      rw [show (∑ g, (p.mass g : ℂ) * (b d * e g d)) = b d * weightedCoeff e p (fun _ => 1) d by
        rw [weightedCoeff, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring]
      simp only [b, f]
      rw [mul_assoc, Complex.conj_mul']
      push_cast
      rfl
    rw [hμdef, Complex.ofReal_sum, Finset.sum_congr rfl fun d _ => h1 d, Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
  have hC1 : μ ≤ ∑ g, p.mass g * ‖∑ d, b d * e g d‖ := by
    calc μ = ‖(μ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hμ0]
      _ = ‖∑ g, (p.mass g : ℂ) * ∑ d, b d * e g d‖ := by rw [hμC]
      _ ≤ ∑ g, ‖(p.mass g : ℂ) * ∑ d, b d * e g d‖ := norm_sum_le _ _
      _ = ∑ g, p.mass g * ‖∑ d, b d * e g d‖ := Finset.sum_congr rfl fun g _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg g)]
  -- the even moment with signed sums of `T` (pairing with the roles of `G` and `D` swapped)
  have hmom := he.swap.sum_mass_norm_pow_le T p b hb k
  beta_reduce at hmom
  have hC2 : μ ^ (k + k) ≤ ∑ z, signedMass T (halfSigns k) z * f z := by
    calc μ ^ (k + k) ≤ (∑ g, p.mass g * ‖∑ d, b d * e g d‖) ^ (k + k) :=
          pow_le_pow_left₀ hμ0 hC1 _
      _ ≤ ∑ g, p.mass g * ‖∑ d, b d * e g d‖ ^ (k + k) :=
          pow_sum_le_sum_pow _ _ p.nonneg p.total (fun _ => norm_nonneg _) _
      _ ≤ _ := hmom.trans (le_of_eq (Finset.sum_congr rfl fun z _ => by rw [hfe z]))
  have hC3 : (∑ z, signedMass T (halfSigns k) z * f z) ^ 2 ≤ c * N1 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (signedMass T (halfSigns k)) f
    rwa [sum_signedMass_sq] at h
  have hC4 : (μ ^ (k + k)) ^ 2 ≤ c * N1 :=
    (pow_le_pow_left₀ (pow_nonneg hμ0 _) hC2 2).trans hC3
  -- the tangent-line inequality: `N_R ≤ μ^{2a} N_1`
  have hwpow : ∀ y, w y = (f y ^ 2) ^ (2 * (k + k) + 1) := fun y => pow_right_comm _ _ _
  have hNR' : ∑ y, (f y ^ 2) ^ (2 * (k + k) + 1) = NR :=
    Finset.sum_congr rfl fun y _ => (hwpow y).symm
  have hμ' : μ = (∑ y, (f y ^ 2) ^ (2 * (k + k) + 2)) / NR := by
    rw [hμdef, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hT y, hwpow y]
    ring
  have hD := moment_le_tilt (fun y => f y ^ 2) (fun y => sq_nonneg _) (2 * (k + k))
    (by rw [hNR']; exact hNRpos)
  rw [hNR', ← hμ'] at hD
  -- combine: `N_R ≤ c N_1²`, then take logarithms
  have hfin : NR ≤ c * N1 * N1 := by
    calc NR ≤ μ ^ (2 * (k + k)) * N1 := hD
      _ = (μ ^ (k + k)) ^ 2 * N1 := by rw [← pow_mul, mul_comm 2]
      _ ≤ c * N1 * N1 := mul_le_mul_of_nonneg_right hC4 hN1pos.le
  have hbits := bits_le_bits hNRpos hfin
  rw [bits_mul (mul_pos hcpos hN1pos).ne' hN1pos.ne', bits_mul hcpos.ne' hN1pos.ne'] at hbits
  have hb1 := bits_nonneg hN1
  linarith

end ApproximateDuality
