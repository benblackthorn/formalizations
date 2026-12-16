module

public import ADLog

/-! # From level-set counts to power sums

A numerical lemma for Section 8. If every level set `{f ≥ 2^{-u}}` has at most
`2^{g + C x log(2 + M/x)}` points with `x = Q u`, then `∑ f^t ≤ 2^{g + 8 C M 2^{-t/(2CQ)} + 3}`
once `t ≥ 8 C Q`. The exponent `C x log(2 + M/x)` is at most `t u / 2 + 8 C M 2^{-t/(2CQ)}`, by
`log 3 ≤ 2` when `x ≥ M` and by `ln z ≤ z - 1` when `x < M`. The power sum is then cut into
the finitely many slices `2^{-2(j+1)/t} ≤ f < 2^{-2j/t}`, each contributing at most
`2^{g + err + 1 - j}`, and the geometric series absorbs the rest.
-/

public section
noncomputable section

namespace ApproximateDuality

/-! ### Logarithmic estimates -/

/-- The crude bound `log₂ z ≤ 2 z` for `z > 0`. -/
theorem bits_le_two_mul {z : ℝ} (hz : 0 < z) : bits z ≤ 2 * z := by
  have hlog := Real.log_le_sub_one_of_pos hz
  have hl2 : 1 / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (two_pos : (0 : ℝ) < 2)
    norm_num at this
    linarith
  unfold bits
  rw [div_le_iff₀ log_two_pos']
  nlinarith [mul_le_mul_of_nonneg_left hl2 hz.le]

/-- Shifting the crude bound by `2^{-s}`: `log₂ w ≤ s + 2 w 2^{-s}` for `w > 0`. -/
theorem bits_le_add_two_mul {w : ℝ} (hw : 0 < w) (s : ℝ) :
    bits w ≤ s + 2 * w * (2 : ℝ) ^ (-s) := by
  have h1 := bits_le_two_mul (mul_pos hw (Real.rpow_pos_of_pos two_pos (-s)))
  rw [bits_mul_pos hw (Real.rpow_pos_of_pos two_pos (-s)), bits_rpow_two] at h1
  linarith

/-- The counting exponent at scale `x = Q u` is at most half of `t u` plus the error
`8 C M 2^{-t/(2CQ)}`. -/
theorem mul_bits_two_add_le {M Q C u : ℝ} {t : ℕ} (hM : 0 ≤ M) (hQ : 0 < Q) (hC : 1 ≤ C)
    (ht : 8 * C * Q ≤ t) (hu : 0 < u) :
    C * (Q * u) * bits (2 + M / (Q * u)) ≤
      t * u / 2 + 8 * C * M * (2 : ℝ) ^ (-(t : ℝ) / (2 * C * Q)) := by
  have hx : 0 < Q * u := mul_pos hQ hu
  have hC0 : 0 < C := by linarith
  have ha : 0 < (2 : ℝ) ^ (-(t : ℝ) / (2 * C * Q)) := Real.rpow_pos_of_pos two_pos _
  have hCx : 0 ≤ C * (Q * u) := by positivity
  have h8 : 8 * C * Q * u ≤ t * u := mul_le_mul_of_nonneg_right ht hu.le
  rcases le_or_gt M (Q * u) with hMx | hMx
  · have h1 : M / (Q * u) ≤ 1 := (div_le_one hx).2 hMx
    have hb : bits (2 + M / (Q * u)) ≤ 2 := by
      have h4 : bits ((2 : ℝ) ^ 2) = 2 := by
        rw [bits_two_pow]
        norm_num
      calc bits (2 + M / (Q * u)) ≤ bits ((2 : ℝ) ^ 2) :=
            bits_le_bits (by positivity) (by nlinarith)
        _ = 2 := h4
    have hle : C * (Q * u) * bits (2 + M / (Q * u)) ≤ C * (Q * u) * 2 :=
      mul_le_mul_of_nonneg_left hb hCx
    have hE : 0 ≤ C * M * (2 : ℝ) ^ (-(t : ℝ) / (2 * C * Q)) := by positivity
    nlinarith
  · have h1 : 1 < M / (Q * u) := (one_lt_div hx).2 hMx
    have hMpos : 0 < M := hx.trans hMx
    have hmono : bits (2 + M / (Q * u)) ≤ bits (3 * M / (Q * u)) :=
      bits_le_bits (by positivity) (by rw [mul_div_assoc]; linarith)
    have hb := bits_le_add_two_mul (w := 3 * M / (Q * u)) (by positivity) ((t : ℝ) / (2 * C * Q))
    rw [← neg_div] at hb
    have hQ0 : Q ≠ 0 := hQ.ne'
    have hu0 : u ≠ 0 := hu.ne'
    have hC0' : C ≠ 0 := hC0.ne'
    have hCxs : C * (Q * u) * ((t : ℝ) / (2 * C * Q)) = t * u / 2 := by
      field_simp
    have hCxw : ∀ a : ℝ, C * (Q * u) * (2 * (3 * M / (Q * u)) * a) = 6 * C * M * a := by
      intro a
      field_simp
      ring
    have hE : 0 ≤ C * M * (2 : ℝ) ^ (-(t : ℝ) / (2 * C * Q)) := by positivity
    calc C * (Q * u) * bits (2 + M / (Q * u)) ≤ C * (Q * u) * bits (3 * M / (Q * u)) :=
          mul_le_mul_of_nonneg_left hmono hCx
      _ ≤ C * (Q * u) * ((t : ℝ) / (2 * C * Q) +
            2 * (3 * M / (Q * u)) * (2 : ℝ) ^ (-(t : ℝ) / (2 * C * Q))) :=
          mul_le_mul_of_nonneg_left hb hCx
      _ = t * u / 2 + 6 * C * M * (2 : ℝ) ^ (-(t : ℝ) / (2 * C * Q)) := by
          rw [mul_add, hCxs, hCxw]
      _ ≤ t * u / 2 + 8 * C * M * (2 : ℝ) ^ (-(t : ℝ) / (2 * C * Q)) := by linarith

/-! ### Layer-cake decomposition -/

/-- The `t`-th power of the threshold `2^{-2(j+1)/t}` is `4^{-(j+1)}`. -/
theorem two_rpow_layer_pow {t : ℕ} (ht : 0 < t) (j : ℕ) :
    ((2 : ℝ) ^ (-(2 * ((j : ℝ) + 1) / t))) ^ t = ((1 : ℝ) / 4) ^ (j + 1) := by
  have ht' : (t : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  have hexp : -(2 * ((j : ℝ) + 1) / t) * (t : ℝ) = -2 * ((j + 1 : ℕ) : ℝ) := by
    rw [neg_mul, div_mul_cancel₀ _ ht']
    push_cast
    ring
  rw [hexp, Real.rpow_mul two_pos.le, Real.rpow_natCast, Real.rpow_neg two_pos.le]
  norm_num

/-- Pointwise layer-cake bound: a value `v ∈ [0, 1]` above the last threshold satisfies
`v^t ≤ ∑_{j ≤ J} 4^{-j} [v ≥ 2^{-2(j+1)/t}]`. -/
theorem pow_le_sum_layers {t : ℕ} (ht : 0 < t) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (J : ℕ)
    (hJ : 0 < v → (2 : ℝ) ^ (-(2 * ((J : ℝ) + 1) / t)) ≤ v) :
    v ^ t ≤ ∑ j ∈ Finset.range (J + 1),
      if (2 : ℝ) ^ (-(2 * ((j : ℝ) + 1) / t)) ≤ v then ((1 : ℝ) / 4) ^ j else 0 := by
  have hnn : ∀ n : ℕ, 0 ≤ ∑ j ∈ Finset.range n,
      (if (2 : ℝ) ^ (-(2 * ((j : ℝ) + 1) / t)) ≤ v then ((1 : ℝ) / 4) ^ j else 0) :=
    fun n => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  rcases hv0.eq_or_lt with h0 | hpos
  · have hvt : v ^ t = 0 := by rw [← h0, zero_pow ht.ne']
    rw [hvt]
    exact hnn _
  · have key : ∀ n : ℕ, (2 : ℝ) ^ (-(2 * ((n : ℝ) + 1) / t)) ≤ v →
        v ^ t ≤ ∑ j ∈ Finset.range (n + 1),
          (if (2 : ℝ) ^ (-(2 * ((j : ℝ) + 1) / t)) ≤ v then ((1 : ℝ) / 4) ^ j else 0) := by
      intro n
      induction n with
      | zero =>
        intro h
        rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        simp only [h, ↓reduceIte, pow_zero]
        exact pow_le_one₀ hv0 hv1
      | succ n ih =>
        intro h
        rw [Finset.sum_range_succ]
        by_cases hprev : (2 : ℝ) ^ (-(2 * ((n : ℝ) + 1) / t)) ≤ v
        · have hterm : 0 ≤ (if (2 : ℝ) ^ (-(2 * (((n + 1 : ℕ) : ℝ) + 1) / t)) ≤ v then
              ((1 : ℝ) / 4) ^ (n + 1) else 0) := by
            simp only [h, ↓reduceIte]
            positivity
          linarith [ih hprev]
        · push Not at hprev
          have hlast : v ^ t ≤ ((1 : ℝ) / 4) ^ (n + 1) := by
            calc v ^ t ≤ ((2 : ℝ) ^ (-(2 * ((n : ℝ) + 1) / t))) ^ t :=
                  pow_le_pow_left₀ hv0 hprev.le t
              _ = ((1 : ℝ) / 4) ^ (n + 1) := two_rpow_layer_pow ht n
          simp only [h, ↓reduceIte]
          linarith [hnn (n + 1)]
    exact key J (hJ hpos)

/-- The partial sums of `∑ 2^{-j}` stay below two. -/
theorem sum_range_half_pow_le (n : ℕ) : ∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ j ≤ 2 := by
  have h : ∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ j = 2 - 2 * ((1 : ℝ) / 2) ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have : 0 ≤ ((1 : ℝ) / 2) ^ n := by positivity
  linarith

/-- Layer-cake summation: if the level set `{f ≥ 2^{-2(j+1)/t}}` has at most `2^{K + 1 + j}`
points for every `j`, then `∑ f^t ≤ 2^{K + 2}`. -/
theorem sum_pow_le_of_layers {D : Type} [Fintype D] (f : D → ℝ) (hf0 : ∀ y, 0 ≤ f y)
    (hf1 : ∀ y, f y ≤ 1) {t : ℕ} (ht : 0 < t) (K : ℝ)
    (hlayer : ∀ j : ℕ, ((Finset.univ.filter fun y =>
      (2 : ℝ) ^ (-(2 * ((j : ℝ) + 1) / t)) ≤ f y).card : ℝ) ≤ (2 : ℝ) ^ (K + 1) * 2 ^ j) :
    ∑ y, f y ^ t ≤ (2 : ℝ) ^ (K + 2) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ y, 0 < f y → (2 : ℝ) ^ (-(2 * ((J : ℝ) + 1) / t)) ≤ f y := by
    refine ⟨Finset.univ.sup fun y => ⌈-(t : ℝ) * bits (f y) / 2⌉₊, fun y hy => ?_⟩
    generalize hJ : (Finset.univ.sup fun y => ⌈-(t : ℝ) * bits (f y) / 2⌉₊) = J
    have h1 : ⌈-(t : ℝ) * bits (f y) / 2⌉₊ ≤ J := by
      rw [← hJ]
      exact Finset.le_sup (f := fun y => ⌈-(t : ℝ) * bits (f y) / 2⌉₊) (Finset.mem_univ y)
    have h2 : -(t : ℝ) * bits (f y) / 2 ≤ J := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    calc (2 : ℝ) ^ (-(2 * ((J : ℝ) + 1) / t)) ≤ 2 ^ bits (f y) := by
          apply Real.rpow_le_rpow_of_exponent_le one_le_two
          rw [neg_le, le_div_iff₀ ht']
          nlinarith
      _ = f y := rpow_bits hy
  calc ∑ y, f y ^ t ≤ ∑ y, ∑ j ∈ Finset.range (J + 1),
        (if (2 : ℝ) ^ (-(2 * ((j : ℝ) + 1) / t)) ≤ f y then ((1 : ℝ) / 4) ^ j else 0) :=
        Finset.sum_le_sum fun y _ => pow_le_sum_layers ht (hf0 y) (hf1 y) J (hJ y)
    _ = ∑ j ∈ Finset.range (J + 1), ((Finset.univ.filter fun y =>
          (2 : ℝ) ^ (-(2 * ((j : ℝ) + 1) / t)) ≤ f y).card : ℝ) * ((1 : ℝ) / 4) ^ j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ (K + 1) * 2 ^ j * ((1 : ℝ) / 4) ^ j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hlayer j) (by positivity)
    _ = (2 : ℝ) ^ (K + 1) * ∑ j ∈ Finset.range (J + 1), ((1 : ℝ) / 2) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
    _ ≤ (2 : ℝ) ^ (K + 1) * 2 :=
        mul_le_mul_of_nonneg_left (sum_range_half_pow_le _) (by positivity)
    _ = (2 : ℝ) ^ (K + 2) := by
        rw [show K + 2 = (K + 1) + 1 by ring, Real.rpow_add two_pos (K + 1) 1, Real.rpow_one]

/-! ### Power sums from level-set counts -/

/-- Section 8 counting lemma: level-set counts of the form `2^{g + C x log(2 + M/x)}` with
`x = Q u` bound the `t`-th power sum by `2^{g + 8 C M 2^{-t/(2CQ)} + 3}` once `t ≥ 8 C Q`. -/
theorem sum_of_count : ∀ {D : Type} [Fintype D] (f : D → ℝ), (∀ y, 0 ≤ f y) → (∀ y, f y ≤ 1) →
      ∀ (g M Q C : ℝ) (t : ℕ), 0 ≤ M → 0 < Q → 1 ≤ C → 8 * C * Q ≤ t →
      (∀ u : ℝ, 0 < u → ∀ S : Finset D, (∀ y ∈ S, (2 : ℝ) ^ (-u) ≤ f y) →
        (S.card : ℝ) ≤ (2 : ℝ) ^ (g + C * (Q * u) * bits (2 + M / (Q * u)))) →
      ∑ y, f y ^ t ≤ (2 : ℝ) ^ (g + 8 * C * M * (2 : ℝ) ^ (-(t : ℝ) / (2 * C * Q)) + 3) := by
  intro D _ f hf0 hf1 g M Q C t hM hQ hC ht hcount
  have htpos : (0 : ℝ) < t := by nlinarith
  have ht0 : 0 < t := by exact_mod_cast htpos
  have hlayer : ∀ j : ℕ, ((Finset.univ.filter fun y =>
      (2 : ℝ) ^ (-(2 * ((j : ℝ) + 1) / t)) ≤ f y).card : ℝ) ≤
      (2 : ℝ) ^ (g + 8 * C * M * (2 : ℝ) ^ (-(t : ℝ) / (2 * C * Q)) + 1) * 2 ^ j := by
    intro j
    have hu : 0 < 2 * ((j : ℝ) + 1) / t := by positivity
    refine (hcount _ hu _ fun y hy => (Finset.mem_filter.1 hy).2).trans ?_
    have hexp := mul_bits_two_add_le hM hQ hC ht hu
    have htu : (t : ℝ) * (2 * ((j : ℝ) + 1) / t) / 2 = j + 1 := by
      field_simp
    calc (2 : ℝ) ^ (g + C * (Q * (2 * ((j : ℝ) + 1) / t)) *
          bits (2 + M / (Q * (2 * ((j : ℝ) + 1) / t)))) ≤
          (2 : ℝ) ^ (g + 8 * C * M * (2 : ℝ) ^ (-(t : ℝ) / (2 * C * Q)) + 1 + (j : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = (2 : ℝ) ^ (g + 8 * C * M * (2 : ℝ) ^ (-(t : ℝ) / (2 * C * Q)) + 1) * 2 ^ j := by
          rw [Real.rpow_add two_pos, Real.rpow_natCast]
  have hsum := sum_pow_le_of_layers f hf0 hf1 ht0 _ hlayer
  exact hsum.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))

end ApproximateDuality
