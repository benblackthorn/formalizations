module

public import ADResults

/-! # Signed sums after enough repetitions (end of Section 4) and the bound (5.1)

For a law `X` of slope at least `α` on a group of log order `n` killed by `q`, take the
one-entry list with `s = 1/α`. Every subgroup costs at least `n` (`cost_of_slope`), so Lemma 4.1
(`nineAt`) gives `H₂(tX) ≥ 0.9 n` for `t ≥ q^C₀ / α` (`nine_of_slope`). The same holds for any
sum of `t` independent copies with fixed signs (`signed_of_nine`), since signs do not change the
collision probability (`signed_collision`). With the exponent of `nine_holds` this is the claim
`signed` (`signed_holds`).

Consequences for Section 5:
* the bound (5.1) `β^(t₁t₂) ≤ E χ(A, B) ≤ 2^(-n/4)` for laws with slopes and admissible even
  lengths (`jensen_of_nine`);
* the least admissible even length satisfies `4(h+1)t² ≤ n/2` with `C₂ = C₀ + 4`
  (`least_even_length`, claim `lengthad`);
* the `3/4` spread of the descent with the exponent of Lemma 4.1 (`spreadAt_of_nine`), and the
  resulting drop in log size with `C₂ = C₀ + 4` (`shrink_of_nine`).
-/

public section
noncomputable section

namespace ApproximateDuality

variable {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]

/-- A law with slope above one lives on the trivial group: on a group with at least two
elements every atom would have mass below `1 / |G|`. -/
theorem card_eq_one_of_slope {p : Law G} {a : ℝ} (ha : 1 < a) (hs : hasSlope p a) :
    Fintype.card G = 1 := by
  by_contra hne
  have hc : (2 : ℝ) ≤ Fintype.card G := by
    have := Fintype.card_pos (α := G)
    exact_mod_cast (by omega : 2 ≤ Fintype.card G)
  have hlt : (Fintype.card G : ℝ) ^ (-a) < (Fintype.card G : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
  have hx : ∀ x, p.mass x ≤ (Fintype.card G : ℝ) ^ (-a) := fun x => by
    have := hs ⊥ x
    rwa [cosetMass_bot, AddSubgroup.index_bot, Nat.card_eq_fintype_card] at this
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hx x
  rw [p.total, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [Real.rpow_neg_one] at hlt
  have h := mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < Fintype.card G)
  rw [mul_inv_cancel₀ (by linarith)] at h
  linarith

/-- Lemma 4.1 for a one-entry list at `s = 1/a`: if `p` has slope `a > 0`, every subgroup costs
at least the log order `n`, so `t ≥ q^C / a` independent draws have collision entropy at least
`0.9 n`. A slope above one forces the trivial group. -/
theorem nine_of_slope {C : ℝ} (h9 : nineAt C) {q : ℕ} (hq : 2 ≤ q) (kill : ∀ x : G, q • x = 0)
    {p : Law G} {a : ℝ} (ha : 0 < a) (hs : hasSlope p a) {t : ℕ} (ht : (q : ℝ) ^ C / a ≤ t) :
    9 / 10 * bits (Fintype.card G) ≤ -bits (∑ z, sumMass (fun _ : Fin t => p) z ^ 2) := by
  rw [← repeatedCollision_single]
  rcases le_or_gt a 1 with ha1 | ha1
  · have hs1 : (1 : ℝ) ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
    exact h9 q hq G kill 1 le_rfl (fun _ => p) (1 / a) _ hs1 (cost_of_slope p ha hs) t
      (by rwa [mul_one_div])
  · rw [card_eq_one_of_slope ha1 hs, Nat.cast_one, bits_one, mul_zero, repeatedCollision,
      neg_nonneg]
    exact bits_nonpos (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (sum_sq_repeatedMass_le_one _ _)

/-- Fixed signs: the sum of `t ≥ q^C / a` independent copies of a law of slope `a`, with the
entries marked by `s` negated, has collision entropy at least `0.9 n`. -/
theorem signed_of_nine {C : ℝ} (h9 : nineAt C) {q : ℕ} (hq : 2 ≤ q) (kill : ∀ x : G, q • x = 0)
    {p : Law G} {a : ℝ} (ha : 0 < a) (hs : hasSlope p a) {t : ℕ} (ht : (q : ℝ) ^ C / a ≤ t)
    (s : Fin t → Bool) :
    9 / 10 * bits (Fintype.card G) ≤ -bits (∑ z, signedMass p s z ^ 2) := by
  rw [sum_signedMass_sq]
  exact nine_of_slope h9 hq kill ha hs ht

/-- Claim `signed`: with the exponent `C₀` of Lemma 4.1, for a group killed by `q` and a law of
slope at least `α > 0`, every sum of `t ≥ q^C₀ / α` independent copies with fixed signs has
collision entropy at least `0.9 n`. -/
theorem signed_holds : ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
    ∀ (p : Law F) (a : ℝ), 0 < a → hasSlope p a → ∀ t : ℕ, (q : ℝ) ^ C / a ≤ t →
    ∀ s : Fin t → Bool, 9 / 10 * bits (Fintype.card F) ≤ -bits (∑ z, signedMass p s z ^ 2) := by
  obtain ⟨C, hC, h9⟩ := nine_holds
  exact ⟨C, hC, fun q hq F _ _ kill p a ha hs t ht s => signed_of_nine h9 hq kill ha hs ht s⟩

/-- Lemma 4.1 gives the `3/4` spread used in the descent, with the same exponent. -/
theorem spreadAt_of_nine {C : ℝ} (h9 : nineAt C) {q : ℕ} (hq : 2 ≤ q) : spreadAt q C := by
  intro F _ _ kill p a t ha _ hs ht
  have h := nine_of_slope h9 hq kill ha hs ht
  have hn : 0 ≤ bits (Fintype.card F) := bits_nonneg (by exact_mod_cast Fintype.card_pos)
  linarith

/-- The bound (5.1) from slopes. For even `t₁ = k + k ≥ q^C / a₁` and `t₂ = m + m ≥ q^C / a₂`
the weighted bias `β` satisfies `β^(t₁t₂) ≤ E χ(A, B) ≤ 2^(-n/4)`, where `A` and `B` are the
signed sums `(t₁/2)(X - X')` and `(t₂/2)(Y - Y')` of independent draws. -/
theorem jensen_of_nine {C : ℝ} (h9 : nineAt C) {q : ℕ} (hq : 2 ≤ q) (kill : ∀ x : G, q • x = 0)
    {e : G → D → ℂ} (he : perfect e) (p : Law G) (r : Law D) (f : G → ℂ) (g : D → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hp : hasSlope p a₁) (hr : hasSlope r a₂) {k m : ℕ}
    (hk : (q : ℝ) ^ C / a₁ ≤ (k + k : ℕ)) (hm : (q : ℝ) ^ C / a₂ ≤ (m + m : ℕ)) :
    ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ ^ ((k + k) * (m + m)) ≤
        ‖∑ z, ∑ w, (signedMass p (halfSigns k) z : ℂ) * signedMass r (halfSigns m) w * e z w‖ ∧
      ‖∑ z, ∑ w, (signedMass p (halfSigns k) z : ℂ) * signedMass r (halfSigns m) w * e z w‖ ≤
        (2 : ℝ) ^ (-bits (Fintype.card G) / 4) := by
  refine ⟨he.bias_pow_le_signed p r f g hf hg k m, ?_⟩
  have hX := signed_of_nine h9 hq kill ha₁ hp hk (halfSigns k)
  have hY := signed_of_nine h9 hq (he.nsmul_eq_zero kill) ha₂ hr hm (halfSigns m)
  have hN : (0 : ℝ) < Fintype.card D := Nat.cast_pos.2 Fintype.card_pos
  have hc₁ : 0 < ∑ z, signedMass p (halfSigns k) z ^ 2 := by
    rw [sum_signedMass_sq]
    simpa only [sumLaw_mass] using sum_sq_mass_pos (sumLaw fun _ : Fin (k + k) => p)
  have hc₂ : 0 < ∑ w, signedMass r (halfSigns m) w ^ 2 := by
    rw [sum_signedMass_sq]
    simpa only [sumLaw_mass] using sum_sq_mass_pos (sumLaw fun _ : Fin (m + m) => r)
  have hn : 0 ≤ bits (Fintype.card G) := bits_nonneg (by exact_mod_cast Fintype.card_pos)
  refine (he.norm_sum_real_mul_le _ _).trans ?_
  rw [← two_rpow_bits_div_two hN, ← two_rpow_bits_div_two hc₁, ← two_rpow_bits_div_two hc₂,
    ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  rw [← he.card_eq] at hY ⊢
  linarith

/-- Claim `lengthad` with `C₂ = C₀ + 4`: for `1 ≤ h ≤ n` and `α = q^(C₀+4) √(h/n) < 1`, the
least even `t ≥ q^C₀ / α` satisfies `4 (h + 1) t² ≤ n / 2`. -/
theorem least_even_length {q C₀ h n : ℝ} (hq : 2 ≤ q) (hC : 0 ≤ C₀) (hh : 1 ≤ h) (hhn : h ≤ n)
    (ha : q ^ (C₀ + 4) * Real.sqrt (h / n) < 1) :
    ∃ t : ℕ, Even t ∧ q ^ C₀ / (q ^ (C₀ + 4) * Real.sqrt (h / n)) ≤ t ∧
      (∀ t' : ℕ, Even t' → q ^ C₀ / (q ^ (C₀ + 4) * Real.sqrt (h / n)) ≤ t' → t ≤ t') ∧
      4 * (h + 1) * (t : ℝ) ^ 2 ≤ n / 2 := by
  obtain ⟨h1, h2, h3⟩ := even_length hq hC hh hhn ha
  refine ⟨2 * ⌈q ^ C₀ / (q ^ (C₀ + 4) * Real.sqrt (h / n)) / 2⌉₊, h1, h2,
    fun t' ht' hle => ?_, h3⟩
  obtain ⟨j, rfl⟩ := ht'
  have hj : ⌈q ^ C₀ / (q ^ (C₀ + 4) * Real.sqrt (h / n)) / 2⌉₊ ≤ j := by
    rw [Nat.ceil_le]
    push_cast at hle
    linarith
  omega

/-- The descent step with `C₂ = C₀ + 4`, where `C₀` is the exponent of Lemma 4.1: if both
laws have slope `q^(C₀+4) √(h/n) < 1` and the weighted bias is at least `2^(-(h+1))`, the log
order is at most `n / 2`. -/
theorem shrink_of_nine {C h n : ℝ} (h9 : nineAt C) (hC : 0 ≤ C) {q : ℕ} (hq : 2 ≤ q)
    (hh : 1 ≤ h) (hn : h ≤ n) (ha : (q : ℝ) ^ (C + 4) * Real.sqrt (h / n) < 1)
    (kill : ∀ x : G, q • x = 0) {e : G → D → ℂ} (he : perfect e)
    (p : Law G) (r : Law D) (f : G → ℂ) (g : D → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1)
    (hp : hasSlope p ((q : ℝ) ^ (C + 4) * Real.sqrt (h / n)))
    (hr : hasSlope r ((q : ℝ) ^ (C + 4) * Real.sqrt (h / n)))
    (hb : (2 : ℝ) ^ (-(h + 1)) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖) :
    bits (Fintype.card G) ≤ n / 2 :=
  shrink hq hC (spreadAt_of_nine h9 hq) hh hn ha kill he p r f g hf hg hp hr hb

end ApproximateDuality
