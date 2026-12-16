module

public import ADCost

/-! The quantitative statements used in the proof of the rate for repeated sums. -/

public section
noncomputable section

namespace ApproximateDuality

variable {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]

/-- Lemma 4.1 with one exponent for all lists. -/
@[expose] def nineAt (C : ℝ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
  ∀ k : ℕ, 1 ≤ k → ∀ (p : Fin k → Law F) (s M : ℝ), 1 ≤ s →
  (∀ B, M ≤ costM p s B) → ∀ t : ℕ, (q : ℝ) ^ C * s ≤ t →
  9 / 10 * M ≤ repeatedCollision p t

/-- Spread in the sense of Section 8, measured by quotient collision entropy. -/
@[expose] def isSpread (p : Law G) (b : ℝ) : Prop :=
  ∀ B : AddSubgroup G, b * (bits (Fintype.card G) - logSize B) ≤ collision p B

/-- Relative estimate for the deficit in collision entropy. -/
@[expose] def relativeAt (C : ℝ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
  ∀ (p : Law F) (b : ℝ), 0 < b → b ≤ 1 → isSpread p b →
  ∀ t : ℕ, (q : ℝ) ^ C / b ≤ t →
    bits (Fintype.card F) - -bits (∑ z, sumMass (fun _ : Fin t => p) z ^ 2) ≤
    (bits (Fintype.card F) - -bits (∑ z, p.mass z ^ 2)) / 4

/-- A weighted coefficient of the sum law. -/
@[expose] def weightedCoeff (e : G → D → ℂ) (p : Law G) (f : G → ℂ) (y : D) : ℂ :=
  ∑ x, (p.mass x : ℂ) * f x * e x y

/-- Bound for any subset of the large spectrum, hence also the full spectrum. -/
@[expose] def spectrumAt (C : ℝ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ (F B : Type) [Fintype F] [Fintype B] [AddCommGroup F] [AddCommGroup B],
  (∀ x : F, q • x = 0) → ∀ e : F → B → ℂ, perfect e →
  ∀ k : ℕ, 1 ≤ k → ∀ (p : Fin k → Law F) (s M : ℝ), 1 ≤ s → 0 ≤ M →
  (∀ H, M ≤ costM p s H) → ∀ (f : F → ℂ), (∀ x, ‖f x‖ ≤ 1) →
  ∀ (u : ℝ), 0 < u → ∀ S : Finset B, (∀ y ∈ S, (2 : ℝ) ^ (-u) ≤
      ‖weightedCoeff e (sumLaw p) f y‖) →
    let K := (q : ℝ) ^ C * s * u
    (S.card : ℝ) ≤ (2 : ℝ) ^ (bits (Fintype.card F) - M + C * K * bits (2 + M / K))

/-- Lemma 4.1 is uniform in q once the per-scale constant is uniform. -/
theorem nine_of_listScale {A : ℝ} (hA : 0 ≤ A) (h : ∀ q : ℕ, 2 ≤ q → listScale q A) :
    nineAt (A + 8001) := by
  intro q hq F _ _ kill k hk p s M hs hM t ht
  have hs0 := zero_lt_one.trans_le hs
  have hb : 0 < 1/s := by positivity
  have hb1 : 1/s ≤ 1 := (div_le_one hs0).mpr hs
  have hL := Nat.clog_pos (by decide : 1 < 2) (show 1 < q from hq)
  obtain ⟨B, _, hB⟩ := lemNine_of_scale p s (Nat.clog 2 q) ⌈(q : ℝ) ^ A * s⌉₊ hL
    (fun j hj => h q hq F kill k hk p s hs j (Nat.ceil_le.mp hj))
  have hlen := scale_cutoff hq hA hb hb1 (t := t) (by simpa using ht)
  simp only [one_div, div_inv_eq_mul] at hlen
  exact (mul_le_mul_of_nonneg_left (hM B) (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans (hB t hlen)

end ApproximateDuality
