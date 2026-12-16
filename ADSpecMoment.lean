module

public import ADRestrict

/-! # The moment step for the large spectrum (Section 8.2)

If every character in the support of a spread law `r` sees a weighted coefficient of the sum
law of size at least `2^{-u}`, aligning the phases on the second variable turns the averaged
coefficient into a weighted bias at least `2^{-u}`. Raising it to the even power `a b'` with
`a ≈ q^A s` and `b' ≈ q^B / b` and comparing with the collision bound, Lemma 4.1 (`nineAt`)
and the relative estimate (`relativeAt`) give `M ≤ q^{A+B+12} s u / (2b)`.
-/

public section
noncomputable section

namespace ApproximateDuality

open scoped ComplexConjugate

/-- A bounded phase aligning a complex function with its modulus. -/
theorem exists_phase_align {D : Type} (w : D → ℂ) :
    ∃ g : D → ℂ, (∀ y, ‖g y‖ ≤ 1) ∧ ∀ y, g y * w y = (‖w y‖ : ℂ) := by
  refine ⟨fun y => conj (w y) / (‖w y‖ : ℂ), fun y => ?_, fun y => ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  · by_cases hw : w y = 0
    · simp [hw]
    · have hn : (‖w y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
      rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn]
      ring

/-- Aligning the phases on the second variable: if every coefficient in the support of `r`
has modulus at least `2^{-u}`, some bounded weight `g` gives a weighted bias at least `2^{-u}`. -/
theorem exists_aligned_bias {G D : Type} [Fintype G] [Fintype D] (e : G → D → ℂ) (P : Law G)
    (r : Law D) (f : G → ℂ) {u : ℝ}
    (hbig : ∀ y, 0 < r.mass y → (2 : ℝ) ^ (-u) ≤ ‖weightedCoeff e P f y‖) :
    ∃ g : D → ℂ, (∀ y, ‖g y‖ ≤ 1) ∧
      (2 : ℝ) ^ (-u) ≤ ‖∑ x, ∑ y, (P.mass x : ℂ) * r.mass y * f x * g y * e x y‖ := by
  obtain ⟨g, hg, hgw⟩ := exists_phase_align (weightedCoeff e P f)
  refine ⟨g, hg, ?_⟩
  have hsum : ∑ x, ∑ y, (P.mass x : ℂ) * r.mass y * f x * g y * e x y =
      ((∑ y, r.mass y * ‖weightedCoeff e P f y‖ : ℝ) : ℂ) := by
    rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hgw y]
    unfold weightedCoeff
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hnn : 0 ≤ ∑ y, r.mass y * ‖weightedCoeff e P f y‖ :=
    Finset.sum_nonneg fun y _ => mul_nonneg (r.nonneg y) (norm_nonneg _)
  rw [hsum, Complex.norm_of_nonneg hnn]
  calc (2 : ℝ) ^ (-u) = ∑ y, r.mass y * (2 : ℝ) ^ (-u) := by
        rw [← Finset.sum_mul, r.total, one_mul]
    _ ≤ ∑ y, r.mass y * ‖weightedCoeff e P f y‖ := Finset.sum_le_sum fun y _ => by
        rcases (r.nonneg y).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hbig y hpos) hpos.le

/-- An even natural number between `x` and `4 x`, for `x ≥ 1`. -/
theorem exists_even_between {x : ℝ} (hx : 1 ≤ x) :
    ∃ a : ℕ, Even a ∧ x ≤ a ∧ (a : ℝ) ≤ 4 * x := by
  refine ⟨2 * ⌈x⌉₊, even_two_mul _, ?_, ?_⟩
  · have h1 := Nat.le_ceil x
    have h0 : (0 : ℝ) ≤ ⌈x⌉₊ := Nat.cast_nonneg _
    push_cast
    linarith
  · have h1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
    push_cast
    linarith

/-- The moment step of Section 8.2: a spread law supported on the large spectrum forces
`M ≤ q^{A+B+12} s u / (2b)`, where `M` is the cost lower bound (`v' - g` in the notes). -/
theorem spectrum_step {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h9 : nineAt A) (hr : relativeAt B) {q : ℕ} (hq : 2 ≤ q)
    {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]
    (kill : ∀ x : G, q • x = 0) {e : G → D → ℂ} (he : perfect e)
    {k : ℕ} (hk : 1 ≤ k) (p : Fin k → Law G) (s M b u : ℝ) (hs : 1 ≤ s)
    (hM : ∀ H, M ≤ costM p s H) (hb : 0 < b) (hb1 : b ≤ 1) (hu : 0 < u)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (r : Law D) (hrb : isSpread r b)
    (hd : bits (Fintype.card D) - M ≤ -bits (∑ z, r.mass z ^ 2))
    (hbig : ∀ y, 0 < r.mass y → (2 : ℝ) ^ (-u) ≤ ‖weightedCoeff e (sumLaw p) f y‖) :
    M ≤ (q : ℝ) ^ (A + B + 12) * s * u / (2 * b) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hqA : 1 ≤ (q : ℝ) ^ A := Real.one_le_rpow hq1 (by linarith)
  have hqB : 1 ≤ (q : ℝ) ^ B := Real.one_le_rpow hq1 (by linarith)
  obtain ⟨a, ha, ha_lo, ha_hi⟩ := exists_even_between (x := (q : ℝ) ^ A * s) (by nlinarith)
  obtain ⟨c, hc, hc_lo, hc_hi⟩ := exists_even_between (x := (q : ℝ) ^ B / b)
    (by rw [le_div_iff₀ hb]; nlinarith)
  -- Lemma 4.1 for the list and the relative estimate for the spread law.
  have h9a : 9 / 10 * M ≤ repeatedCollision p a := h9 q hq G kill k hk p s M hs hM a ha_lo
  have hrc := hr q hq D (he.nsmul_eq_zero kill) r b hb hb1 hrb c hc_lo
  -- The weighted bias and its even moment.
  obtain ⟨g, hg, hbias⟩ := exists_aligned_bias e (sumLaw p) r f hbig
  have hpow := he.bias_pow_le_rpow (sumLaw p) r f g hf hg ha hc
  have hlow : (2 : ℝ) ^ (-u * ((a * c : ℕ) : ℝ)) ≤
      ‖∑ x, ∑ y, ((sumLaw p).mass x : ℂ) * r.mass y * f x * g y * e x y‖ ^ (a * c) := by
    rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hbias _
  have hexp := (Real.rpow_le_rpow_left_iff one_lt_two).1 (hlow.trans hpow)
  have hrep : -bits (∑ z, sumMass (fun _ : Fin a => sumLaw p) z ^ 2) = repeatedCollision p a := by
    unfold repeatedCollision
    simp only [repeatedMass_eq]
  rw [hrep, he.card_eq] at hexp
  push_cast at hexp
  -- The size of the moment.
  have hW0 : 0 ≤ (4 * ((q : ℝ) ^ A * s)) * (4 * ((q : ℝ) ^ B / b)) := by positivity
  have hac : (a : ℝ) * c ≤ (4 * ((q : ℝ) ^ A * s)) * (4 * ((q : ℝ) ^ B / b)) :=
    mul_le_mul ha_hi hc_hi (Nat.cast_nonneg c) (by positivity)
  have hW : u * ((a : ℝ) * c) ≤ u * ((4 * ((q : ℝ) ^ A * s)) * (4 * ((q : ℝ) ^ B / b))) :=
    mul_le_mul_of_nonneg_left hac hu.le
  have hmain : 13 * M ≤ 40 * (u * ((4 * ((q : ℝ) ^ A * s)) * (4 * ((q : ℝ) ^ B / b)))) := by
    nlinarith
  have htarget : (q : ℝ) ^ (A + B + 12) * s * u / (2 * b) =
      (q : ℝ) ^ 12 / 32 * (u * ((4 * ((q : ℝ) ^ A * s)) * (4 * ((q : ℝ) ^ B / b)))) := by
    rw [Real.rpow_add hq0, Real.rpow_add hq0, show (q : ℝ) ^ (12 : ℝ) = (q : ℝ) ^ 12 by norm_num]
    field_simp
    ring
  have h12 : (128 : ℝ) ≤ (q : ℝ) ^ 12 / 32 := by
    have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have : (2 : ℝ) ^ 12 ≤ (q : ℝ) ^ 12 := pow_le_pow_left₀ (by norm_num) h2 12
    linarith
  have huW : 0 ≤ u * ((4 * ((q : ℝ) ^ A * s)) * (4 * ((q : ℝ) ^ B / b))) :=
    mul_nonneg hu.le hW0
  rw [htarget]
  nlinarith [mul_le_mul_of_nonneg_right h12 huW]

end ApproximateDuality
