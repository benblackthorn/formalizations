module

public import WalshRank

/-! # Finite averaging of complex arrays -/

public section

namespace WalshRank.Bridge

variable {A : Type} [Fintype A] {Ω : Type} [Fintype Ω]

/-- The sum of the squared moduli of the entries of a finite complex array. -/
noncomputable def energy (f : A → ℂ) : ℝ := ∑ x, ‖f x‖ ^ 2

-- The mixed terms vanish after summing zero-mean increments.
private theorem sum_energy_add (Z : Ω → A → ℂ) (T : A → ℂ)
    (hzero : ∀ x, ∑ i, Z i x = 0) :
    (∑ i, energy (Z i + T)) = (∑ i, energy (Z i)) + (Fintype.card Ω : ℝ) * energy T := by
  have hentry (x : A) : (∑ i, (Z i x * star (T x)).re) = 0 := by
    change (∑ i, Complex.reAddGroupHom (Z i x * star (T x))) = 0
    rw [← map_sum, ← Finset.sum_mul, hzero x, zero_mul, map_zero]
  have hcross : (∑ i, ∑ x, (Z i x * star (T x)).re) = 0 := by
    rw [Finset.sum_comm]
    simp only [hentry, Finset.sum_const_zero]
  simp only [energy, Pi.add_apply, Complex.sq_norm, Complex.normSq_add, ← Complex.star_def,
    Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem mass2_smul (a : ℂ) (M : PhaseMat A) :
    mass2 (a • M) = ‖a‖ ^ 2 * mass2 M := by
  simp only [mass2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

/-- Approximate a mean on any finite set with `q` samples drawn with replacement. -/
theorem sample_array [Nonempty Ω] (X : Ω → A → ℂ) (Y : A → ℂ) (B : ℝ)
    (hmean : ∀ x, (∑ i, X i x) / (Fintype.card Ω : ℂ) = Y x)
    (hmass : ∀ i, energy (X i) ≤ B) (q : ℕ) (hq : 0 < q) :
    ∃ r : Fin q → Ω, energy ((q : ℂ)⁻¹ • (∑ i, X (r i)) - Y) ≤ B / q := by
  let Z : Ω → A → ℂ := fun i => X i - Y
  have hcard : (Fintype.card Ω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hzero (x : A) : ∑ i, Z i x = 0 := by
    simp only [Z, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [(div_eq_iff hcard).mp (hmean x), mul_comm, sub_self]
  have hcentered : (∑ i, energy (Z i)) ≤ (Fintype.card Ω : ℝ) * B := by
    have hdecomp : (∑ i, energy (X i)) =
        (∑ i, energy (Z i)) + (Fintype.card Ω : ℝ) * energy Y := by
      simpa only [Z, sub_add_cancel] using sum_energy_add Z Y hzero
    have hY : 0 ≤ energy Y := Finset.sum_nonneg fun x _ => sq_nonneg ‖Y x‖
    calc
      _ ≤ (∑ i, energy (Z i)) + (Fintype.card Ω : ℝ) * energy Y :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hY)
      _ = ∑ i, energy (X i) := hdecomp.symm
      _ ≤ ∑ _i : Ω, B := Finset.sum_le_sum fun i _ => hmass i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hstep (T : A → ℂ) : ∃ i, energy (Z i + T) ≤ B + energy T := by
    have hsum : (∑ i, energy (Z i + T)) ≤ ∑ _i : Ω, (B + energy T) := by
      rw [sum_energy_add Z T hzero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add]
      exact add_le_add hcentered le_rfl
    obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
    exact ⟨i, hi⟩
  have hpartial (k : ℕ) : ∃ r : Fin k → Ω, energy (∑ i, Z (r i)) ≤ (k : ℝ) * B := by
    induction k with
    | zero => exact ⟨Fin.elim0, by simp [energy]⟩
    | succ k ih =>
      obtain ⟨r, hr⟩ := ih
      obtain ⟨i, hi⟩ := hstep (∑ j, Z (r j))
      refine ⟨Fin.cons i r, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_succ, add_mul, one_mul]
      rw [add_comm ((k : ℝ) * B) B]
      exact hi.trans (add_le_add le_rfl hr)
  obtain ⟨r, hr⟩ := hpartial q
  refine ⟨r, ?_⟩
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have herror : (q : ℂ)⁻¹ • (∑ i, X (r i)) - Y = (q : ℂ)⁻¹ • ∑ i, Z (r i) := by
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_sub, smul_smul, inv_mul_cancel₀ hqC, one_smul]
  have hscale (a : ℂ) (M : A → ℂ) :
      energy (a • M) = ‖a‖ ^ 2 * energy M := by
    simp only [energy, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  rw [herror, hscale, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ ((q : ℝ)⁻¹) ^ 2 * ((q : ℝ) * B) :=
      mul_le_mul_of_nonneg_left hr (sq_nonneg _)
    _ = B / q := by
      rw [pow_two, mul_assoc, ← mul_assoc ((q : ℝ)⁻¹) (q : ℝ) B, inv_mul_cancel₀ hqR,
        one_mul, div_eq_mul_inv, mul_comm]

/-- A uniform mean of phase matrices can be approximated by `q` samples with replacement. -/
theorem sample_phaseMat [Nonempty Ω] (X : Ω → PhaseMat A) (Y : PhaseMat A) (B : ℝ)
    (hmean : ∀ x y, (∑ i, X i x y) / (Fintype.card Ω : ℂ) = Y x y)
    (hmass : ∀ i, mass2 (X i) ≤ B) (q : ℕ) (hq : 0 < q) :
    ∃ r : Fin q → Ω, mass2 ((q : ℂ)⁻¹ • (∑ i, X (r i)) - Y) ≤ B / q := by
  have h : ∀ i, energy (fun a : A × A => X i a.1 a.2) ≤ B := by
    intro i
    simpa only [energy, Fintype.sum_prod_type, mass2] using hmass i
  obtain ⟨r, hr⟩ := sample_array (fun i (a : A × A) => X i a.1 a.2)
    (fun a => Y a.1 a.2) B (fun a => hmean a.1 a.2) h q hq
  refine ⟨r, ?_⟩
  simpa only [energy, Fintype.sum_prod_type, mass2, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply] using hr

end WalshRank.Bridge
