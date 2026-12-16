module

public import ADSpread

/-! Taking the cost of the subgroup supplied by the conditional tuple argument. -/

public section
noncomputable section

namespace ApproximateDuality

/-- One exponent works for all killing integers and list lengths. -/
theorem record_exponent {C : ℝ} (hC : 1 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ q : ℕ, 2 ≤ q → 25 * (2 + C * (q : ℝ) ^ 3) ≤ (q : ℝ) ^ A := by
  have hc : 1 ≤ 25 * (2 + C) := by linarith
  have hb := bits_nonneg hc
  refine ⟨bits (25 * (2 + C)) + 3, by linarith, fun q hq => ?_⟩
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1 : 1 ≤ (q : ℝ) := by linarith
  have h := Real.rpow_le_rpow two_pos.le hq' hb
  rw [rpow_bits (by linarith)] at h
  rw [Real.rpow_add (by linarith : (0 : ℝ) < q),
    show (q : ℝ) ^ (3 : ℝ) = (q : ℝ) ^ (3 : ℕ) by simp]
  have h1 := one_le_pow₀ hq1 (n := 3)
  linarith [mul_le_mul_of_nonneg_right h (zero_le_one.trans h1)]

variable {G Ω : Type} [Fintype G] [AddCommGroup G] [Fintype Ω] {k : ℕ}

/-- A random subgroup test gives a deterministic test. The factor 2a counts
the entries with each fixed list index in the first half of the blocks. -/
theorem cost_of_record (p : Fin k → Law G) (μ : Law Ω) (B : Ω → AddSubgroup G)
    {s d R K : ℝ} {a : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a) (hK : 25 * (2 + K) * s ≤ a)
    (hd : d ≤ R)
    (hsize : ∑ x, μ.mass x * logSize (B x) ≤ 102 / 100 * R)
    (hcost : 2 * (a : ℝ) * (∑ x, μ.mass x * ∑ i, collision (p i) (B x)) ≤ 2*d + K*R) :
    ∃ H : AddSubgroup G, costM p s H ≤ 104 / 100 * R := by
  obtain ⟨H, hH⟩ := Finite.exists_min (costM p s)
  have hs0 := zero_le_one.trans hs
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha
  let E := ∑ x, μ.mass x * ∑ i, collision (p i) (B x)
  have hc : 2 * (a : ℝ) * E ≤ (2 + K) * R := by dsimp [E]; linarith
  have hR : 0 ≤ R := by
    have hl : 0 ≤ ∑ x, μ.mass x * logSize (B x) := Finset.sum_nonneg fun x _ =>
      mul_nonneg (μ.nonneg _) (logSize_nonneg (B x))
    linarith
  have hE : s * E ≤ 2 / 100 * R := by
    apply le_of_mul_le_mul_left _ ha0
    linarith [mul_le_mul_of_nonneg_right hK hR, mul_le_mul_of_nonneg_left hc hs0]
  refine ⟨H, ?_⟩
  calc
    costM p s H = ∑ x, μ.mass x * costM p s H := by rw [← Finset.sum_mul, μ.total, one_mul]
    _ ≤ ∑ x, μ.mass x * costM p s (B x) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hH _) (μ.nonneg _)
    _ = (∑ x, μ.mass x * logSize (B x)) + s * E := by
      simp only [costM, E, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      simp only [mul_left_comm s]
    _ ≤ _ := by linarith

/-- The exact right side of the per-scale estimate, before its factor 1.04. -/
@[expose] def scaleBound (p : Fin k → Law G) (q a : ℕ) : ℝ :=
  repeatedCollision p (4*a) + 57 * Nat.clog 2 q *
    (repeatedCollision p (4*a) - repeatedCollision p a)

theorem collision_le_scaleBound (p : Fin k → Law G) (q a : ℕ) :
    repeatedCollision p (4*a) ≤ scaleBound p q a :=
  le_add_of_nonneg_right (mul_nonneg (by positivity)
    (sub_nonneg.mpr (repeatedCollision_mono p (by omega))))

/-- A per-scale cost bound for an arbitrary nonempty list. -/
@[expose] def listScale (q : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
  ∀ (k : ℕ), 1 ≤ k → ∀ (p : Fin k → Law F) (s : ℝ), 1 ≤ s →
  ∀ a : ℕ, (q : ℝ) ^ A * s ≤ a →
    ∃ B : AddSubgroup F, costM p s B ≤ 104 / 100 * scaleBound p q a

theorem listScale.single {q : ℕ} {A : ℝ} (hl : listScale q A) : scaleEstimate q A := by
  intro F _ _ kill p b hb hb' a ha
  rw [← mul_one_div] at ha
  exact hl F kill 1 le_rfl (fun _ => p) (1/b) ((one_le_div hb).mpr hb') a ha

end ApproximateDuality
