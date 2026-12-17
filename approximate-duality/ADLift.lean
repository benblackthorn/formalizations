module

public import ADImage
import Mathlib.RingTheory.Localization.Module

/-! # Integer lifts from approximate duality

Theorem 7.1 (`integerLift`) follows from Theorem 1.2 (`duality`). The route is that of
Section 7: detect agreement modulo a power of two `Q`, factor the matrix over the integers
through its rational rank, apply the duality theorem to the dot product modulo the even
denominator `a` of the selected frequency, and read off a rectangle of constant parity.
-/

public section
noncomputable section

namespace ApproximateDuality

open scoped BigOperators
open Classical

/-! ### Base-two logarithms -/

/-! ### Roots of unity -/

/-- The root of unity `exp (2πi m / a)`. -/
def unitRoot (a : ℕ) (m : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * m / a)

/-- Roots of unity multiply by adding exponents. -/
theorem unitRoot_add (a : ℕ) (m m' : ℤ) :
    unitRoot a (m + m') = unitRoot a m * unitRoot a m' := by
  unfold unitRoot
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `exp (2πi m / a) = 1` exactly when `a` divides `m`. -/
theorem unitRoot_eq_one_iff {a : ℕ} (ha : a ≠ 0) (m : ℤ) :
    unitRoot a m = 1 ↔ (a : ℤ) ∣ m := by
  unfold unitRoot
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [div_eq_iff ha'] at hn
    have key : ((m : ℤ) : ℂ) = ((a * n : ℤ) : ℂ) := by
      push_cast
      apply mul_left_cancel₀ hpi
      linear_combination hn
    exact ⟨n, Int.cast_injective key⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    field_simp

/-- Roots of unity lie on the unit circle. -/
theorem norm_unitRoot (a : ℕ) (m : ℤ) : ‖unitRoot a m‖ = 1 := by
  unfold unitRoot
  rw [show 2 * Real.pi * Complex.I * m / a = ((2 * Real.pi * m / a : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Multiplying the exponent by a natural number takes a power. -/
theorem unitRoot_natCast_mul (a k : ℕ) (m : ℤ) : unitRoot a (k * m) = unitRoot a m ^ k := by
  unfold unitRoot
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The frequency `k / Q` equals `b / a` when `k a = b Q`. -/
theorem unitRoot_rescale {a b k Q : ℕ} (hQ : Q ≠ 0) (ha : a ≠ 0) (h : k * a = b * Q) (m : ℤ) :
    unitRoot Q (k * m) = unitRoot a (b * m) := by
  unfold unitRoot
  congr 1
  have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have h' : (k : ℂ) * a = b * Q := by exact_mod_cast h
  rw [div_eq_div_iff hQ' ha']
  push_cast
  linear_combination (2 * Real.pi * Complex.I * m) * h'

/-- Orthogonality of the characters of `ℤ / Q`. -/
theorem sum_unitRoot {Q : ℕ} (hQ : Q ≠ 0) (d : ℤ) :
    ∑ k ∈ Finset.range Q, unitRoot Q (k * d) = if (Q : ℤ) ∣ d then (Q : ℂ) else 0 := by
  simp_rw [unitRoot_natCast_mul]
  split_ifs with h
  · rw [(unitRoot_eq_one_iff hQ d).2 h]
    simp
  · have hw : unitRoot Q d ≠ 1 := fun h1 => h ((unitRoot_eq_one_iff hQ d).1 h1)
    have hQ1 : unitRoot Q d ^ Q = 1 := by
      rw [← unitRoot_natCast_mul, unitRoot_eq_one_iff hQ]
      exact dvd_mul_right _ _
    have hgeom := geom_sum_mul (unitRoot Q d) Q
    rw [hQ1, sub_self] at hgeom
    exact (mul_eq_zero.1 hgeom).resolve_right (sub_ne_zero.2 hw)

/-! ### The dot product pairing modulo `a` -/

/-- The standard character `z ↦ exp (2πi z / a)` of `ZMod a`. -/
def zchar (a : ℕ) (z : ZMod a) : ℂ := unitRoot a (z.val : ℤ)

/-- The standard character on the residue of an integer. -/
theorem zchar_intCast {a : ℕ} [NeZero a] (m : ℤ) : zchar a (m : ZMod a) = unitRoot a m := by
  unfold zchar
  rw [ZMod.val_intCast]
  have h : unitRoot a m = unitRoot a (a * (m / a)) * unitRoot a (m % a) := by
    rw [← unitRoot_add, Int.mul_ediv_add_emod]
  rw [h, (unitRoot_eq_one_iff (NeZero.ne a) _).2 (dvd_mul_right _ _), one_mul]

/-- The standard character is additive. -/
theorem zchar_add {a : ℕ} [NeZero a] (x y : ZMod a) : zchar a (x + y) = zchar a x * zchar a y := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨m', rfl⟩ := ZMod.intCast_surjective y
  rw [← Int.cast_add, zchar_intCast, zchar_intCast, zchar_intCast, unitRoot_add]

/-- The standard character has trivial kernel. -/
theorem zchar_eq_one_iff {a : ℕ} [NeZero a] (z : ZMod a) : zchar a z = 1 ↔ z = 0 := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
  rw [zchar_intCast, unitRoot_eq_one_iff (NeZero.ne a), ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The pairing `(x, y) ↦ exp (2πi x · y / a)` on `(ℤ / a)ⁿ`. -/
def dotPairing (a n : ℕ) (x y : Fin n → ZMod a) : ℂ := zchar a (dot x y)

/-- Pairing against a coordinate vector reads off a coordinate. -/
theorem dot_single {a n : ℕ} (x : Fin n → ZMod a) (l : Fin n) : dot x (Pi.single l 1) = x l := by
  simp [dot, Pi.single_apply]

/-- The dot product pairing modulo `a` is perfect. -/
theorem perfect_dotPairing (a n : ℕ) [NeZero a] :
    perfect (G := Fin n → ZMod a) (D := Fin n → ZMod a) (dotPairing a n) := by
  refine ⟨fun x y => norm_unitRoot _ _, fun x x' y => ?_, fun x y y' => ?_,
    fun x hx => ?_, fun y hy => ?_⟩
  · simp only [dotPairing, dot, ← zchar_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · simp only [dotPairing, dot, ← zchar_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · funext l
    have h := hx (Pi.single l 1)
    rwa [dotPairing, dot_single, zchar_eq_one_iff] at h
  · funext l
    have h := hy (Pi.single l 1)
    rwa [dotPairing, show dot (Pi.single l 1) y = dot y (Pi.single l 1) by
      simp only [dot, mul_comm], dot_single, zchar_eq_one_iff] at h

/-- Theorem 1.2 for `h ≥ 1` without the restriction `h ≤ n`: when `h > n` the two most
likely points already form a rectangle within the stated loss. -/
theorem duality_extended (hdual : duality) : ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (F B : Type) [Fintype F] [Fintype B] [AddCommGroup F] [AddCommGroup B],
      (∀ x : F, q • x = 0) → Fintype.card B ≤ Fintype.card F →
      ∀ e : F → B → ℂ, perfect e →
      ∀ (p : Law F) (r : Law B) (f : F → ℂ) (g : B → ℂ) (h : ℝ),
      (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) → 1 ≤ h →
      (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ →
      rectangle p r e ((q : ℝ) ^ C * Real.sqrt (bits (Fintype.card F) * h)) := by
  obtain ⟨C, hC, hD⟩ := hdual
  refine ⟨C, hC, ?_⟩
  intro q hq F B _ _ _ _ hkill hcard e he p r f g h hf hg hh hbias
  by_cases hhn : h ≤ bits (Fintype.card F)
  · exact hD q hq F B hkill e he p r f g h hf hg (by linarith) hhn
      (fun h1 => absurd h1 (by linarith)) hbias
  · push Not at hhn
    have hn0 : 0 ≤ bits (Fintype.card F) :=
      bits_nonneg (by exact_mod_cast Fintype.card_pos)
    have hq1 : 1 ≤ (q : ℝ) ^ C :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ q)) (by linarith)
    have hsq : bits (Fintype.card F) ≤ Real.sqrt (bits (Fintype.card F) * h) := by
      calc bits (Fintype.card F) = Real.sqrt (bits (Fintype.card F) * bits (Fintype.card F)) :=
            (Real.sqrt_mul_self hn0).symm
        _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hhn.le hn0)
    have hL : bits (Fintype.card F) ≤ (q : ℝ) ^ C * Real.sqrt (bits (Fintype.card F) * h) :=
      hsq.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hq1)
    refine rectangle_point p r e hL (le_trans ?_ hL)
    exact bits_le_bits (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hcard)

/-! ### Parity on a rectangle -/

section Parity

variable {I J : Type} [Fintype I] [Fintype J]

/-- If the parity of `M` is constant on a product of two index sets of masses at least
`2^(-L)`, the parity correlation bound `2^(-u)` forces `u ≤ 2L`. -/
theorem parity_rectangle_bound (p : Law I) (r : Law J) (M : Matrix I J ℤ) {u L : ℝ}
    (hcorr : ∀ (f : I → ℂ) (g : J → ℂ), (∀ i, ‖f i‖ ≤ 1) → (∀ j, ‖g j‖ ≤ 1) →
      ‖∑ i, ∑ j, (p.mass i : ℂ) * r.mass j * f i * g j *
        (if M i j % 2 = 0 then 1 else -1)‖ ≤ (2 : ℝ) ^ (-u))
    (S : I → Prop) (T : J → Prop)
    (hS : (2 : ℝ) ^ (-L) ≤ ∑ i, if S i then p.mass i else 0)
    (hT : (2 : ℝ) ^ (-L) ≤ ∑ j, if T j then r.mass j else 0)
    (hpar : ∀ i i' j j', S i → S i' → T j → T j' → M i j % 2 = M i' j' % 2) :
    u ≤ 2 * L := by
  have hpos : (0 : ℝ) < 2 ^ (-L) := Real.rpow_pos_of_pos two_pos _
  obtain ⟨i₀, hi₀⟩ : ∃ i, S i := by
    by_contra hne
    push Not at hne
    simp only [hne, ↓reduceIte, Finset.sum_const_zero] at hS
    linarith
  obtain ⟨j₀, hj₀⟩ : ∃ j, T j := by
    by_contra hne
    push Not at hne
    simp only [hne, ↓reduceIte, Finset.sum_const_zero] at hT
    linarith
  set σ : ℂ := if M i₀ j₀ % 2 = 0 then 1 else -1 with hσ
  have hσσ : σ * σ = 1 := by
    rw [hσ]
    split_ifs <;> norm_num
  have hσn : ‖σ‖ = 1 := by
    rw [hσ]
    split_ifs <;> simp
  have key := hcorr (fun i => if S i then 1 else 0) (fun j => if T j then σ else 0)
    (fun i => by split_ifs <;> simp) (fun j => by split_ifs <;> simp [hσn])
  have hterm : ∀ i j, (p.mass i : ℂ) * r.mass j * (if S i then 1 else 0) *
      (if T j then σ else 0) * (if M i j % 2 = 0 then 1 else -1) =
      (((if S i then p.mass i else 0) * (if T j then r.mass j else 0) : ℝ) : ℂ) := by
    intro i j
    by_cases hi : S i <;> by_cases hj : T j <;> simp only [hi, hj, ↓reduceIte]
    · have hsign : (if M i j % 2 = 0 then (1 : ℂ) else -1) = σ := by
        rw [hσ, hpar i i₀ j j₀ hi hi₀ hj hj₀]
      rw [hsign]
      push_cast
      linear_combination ((p.mass i : ℂ) * r.mass j) * hσσ
    all_goals simp
  have hsum : ∑ i, ∑ j, (((if S i then p.mass i else 0) * (if T j then r.mass j else 0) : ℝ) : ℂ)
      = (((∑ i, if S i then p.mass i else 0) * (∑ j, if T j then r.mass j else 0) : ℝ) : ℂ) := by
    rw [Finset.sum_mul_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => (Complex.ofReal_sum _ _).symm
  simp_rw [hterm] at key
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hpos.le.trans hS)
    (hpos.le.trans hT))] at key
  have h2L : (2 : ℝ) ^ (-(2 * L)) ≤ 2 ^ (-u) := by
    calc (2 : ℝ) ^ (-(2 * L)) = 2 ^ (-L) * 2 ^ (-L) := by
          rw [← Real.rpow_add two_pos]
          ring_nf
      _ ≤ _ := mul_le_mul hS hT hpos.le (hpos.le.trans hS)
      _ ≤ 2 ^ (-u) := key
  have := (Real.rpow_le_rpow_left_iff one_lt_two).1 h2L
  linarith

end Parity

/-! ### Selecting a frequency -/

section Frequency

variable {I J : Type} [Fintype I] [Fintype J]

/-- Agreement of an integer array with zero on mass at least `ρ`, with `2 ≤ Qρ`, gives a
nonzero frequency modulo `Q` whose bias is at least `ρ / 2`. -/
theorem exists_frequency (p : Law I) (r : Law J) (d : I → J → ℤ) {ρ : ℝ} (hρ : 0 < ρ)
    {Q : ℕ} (hQ : 2 ≤ (Q : ℝ) * ρ)
    (hagree : ρ ≤ ∑ i, ∑ j, if d i j = 0 then p.mass i * r.mass j else 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k < Q ∧
      ρ / 2 ≤ ‖∑ i, ∑ j, (p.mass i : ℂ) * r.mass j * unitRoot Q (k * d i j)‖ := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul] at hQ
    linarith
  set β : ℕ → ℂ := fun k => ∑ i, ∑ j, (p.mass i : ℂ) * r.mass j * unitRoot Q (k * d i j)
    with hβ
  have hβle : ∀ k, ‖β k‖ ≤ 1 := by
    intro k
    calc ‖β k‖ ≤ ∑ i, ∑ j, ‖(p.mass i : ℂ) * r.mass j * unitRoot Q (k * d i j)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ = ∑ i, ∑ j, p.mass i * r.mass j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, norm_mul, norm_unitRoot, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (p.nonneg i),
            abs_of_nonneg (r.nonneg j), mul_one]
      _ = 1 := by rw [← Finset.sum_mul_sum, p.total, r.total, one_mul]
  set R : ℝ := ∑ i, ∑ j, p.mass i * r.mass j * (if (Q : ℤ) ∣ d i j then (Q : ℝ) else 0)
    with hR
  have htot : ∑ k ∈ Finset.range Q, β k = (R : ℂ) := by
    calc ∑ k ∈ Finset.range Q, β k =
          ∑ i, ∑ j, ∑ k ∈ Finset.range Q, (p.mass i : ℂ) * r.mass j * unitRoot Q (k * d i j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ((p.mass i * r.mass j * (if (Q : ℤ) ∣ d i j then (Q : ℝ) else 0) : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, sum_unitRoot hQ0]
          split_ifs <;> push_cast <;> ring
      _ = (R : ℂ) := by
          rw [hR, Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun i _ => (Complex.ofReal_sum _ _).symm
  have hRlow : (Q : ℝ) * ρ ≤ R := by
    refine (mul_le_mul_of_nonneg_left hagree (Nat.cast_nonneg Q)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpr : 0 ≤ p.mass i * r.mass j := mul_nonneg (p.nonneg i) (r.nonneg j)
    split_ifs with h1 h2
    · exact le_of_eq (by ring)
    · exact absurd (h1 ▸ dvd_zero _) h2
    · rw [mul_zero]
      exact mul_nonneg hpr (Nat.cast_nonneg Q)
    · simp
  by_contra hcon
  push Not at hcon
  obtain ⟨Q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hQ0
  rw [Finset.sum_range_succ'] at htot
  have hnorm : ‖∑ k ∈ Finset.range Q', β (k + 1) + β 0‖ ≤ Q' * (ρ / 2) + 1 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (hβle 0))
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range Q', ‖β (k + 1)‖ ≤ ∑ _k ∈ Finset.range Q', ρ / 2 :=
          Finset.sum_le_sum fun k hk =>
            (hcon (k + 1) (by omega) (by simp at hk; omega)).le
      _ = Q' * (ρ / 2) := by simp
  rw [htot, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hRabs := le_abs_self R
  push_cast at hQ hRlow
  nlinarith

end Frequency

/-! ### Integral rank factorization -/

section Factor

open Matrix

variable {I J : Type}

/-- An integer relation `X c = 0` with `c ≠ 0` among the columns of `X` lets the inner
dimension of `X * Y` drop by one, with new left factor `X * E`. The proof runs the Euclidean
algorithm on the entries of `c` by unimodular column operations. -/
theorem exists_narrow_factor {n : ℕ} (X : Matrix I (Fin (n + 1)) ℤ)
    (Y : Matrix (Fin (n + 1)) J ℤ) (c : Fin (n + 1) → ℤ) (hc : c ≠ 0) (hXc : X *ᵥ c = 0) :
    ∃ (E : Matrix (Fin (n + 1)) (Fin n) ℤ) (Y' : Matrix (Fin n) J ℤ), X * E * Y' = X * Y := by
  suffices H : ∀ μ (c : Fin (n + 1) → ℤ), ∑ m, (c m).natAbs = μ →
      ∀ (X : Matrix I (Fin (n + 1)) ℤ) (Y : Matrix (Fin (n + 1)) J ℤ), c ≠ 0 → X *ᵥ c = 0 →
      ∃ (E : Matrix (Fin (n + 1)) (Fin n) ℤ) (Y' : Matrix (Fin n) J ℤ), X * E * Y' = X * Y from
    H _ c rfl X Y hc hXc
  intro μ
  induction μ using Nat.strong_induction_on with
  | _ μ ih =>
  intro c hμ X Y hc hXc
  by_cases hpair : ∃ k l, k ≠ l ∧ c k ≠ 0 ∧ c l ≠ 0
  · obtain ⟨k, l, hkl, hk, hl⟩ := hpair
    wlog hle : (c l).natAbs ≤ (c k).natAbs generalizing k l
    · exact this l k hkl.symm hl hk (not_le.1 hle).le
    let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      Matrix.of fun m m' => if m = k ∧ m' = l then c k / c l else 0
    have hNN : N * N = 0 := by
      ext m m''
      simp only [N, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun m' _ => ?_
      by_cases h1 : m = k ∧ m' = l
      · by_cases h2 : m' = k ∧ m'' = l
        · exact absurd (h1.2.symm.trans h2.1) hkl.symm
        · simp [h2]
      · simp [h1]
    have hTT : (1 + N) * (1 - N) = 1 := by
      calc (1 + N) * (1 - N) = 1 - N * N := by noncomm_ring
        _ = 1 := by rw [hNN, sub_zero]
    have hrow : ∀ m, ((1 - N) *ᵥ c) m = c m - if m = k then c k / c l * c l else 0 := by
      intro m
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      congr 1
      by_cases hm : m = k
      · simp [hm, N, Matrix.mulVec, dotProduct]
      · simp [hm, N, Matrix.mulVec, dotProduct]
    set c' := (1 - N) *ᵥ c with hc'
    have hc'k : c' k = c k % c l := by
      rw [hrow]
      simp only [↓reduceIte]
      rw [Int.emod_def]
      ring
    have hc'm : ∀ m, m ≠ k → c' m = c m := fun m hm => by
      simp only [hrow, hm, ↓reduceIte, sub_zero]
    have hc'0 : c' ≠ 0 := fun h => hl (by rw [← hc'm l hkl.symm, h, Pi.zero_apply])
    have hmod : (c k % c l).natAbs < (c l).natAbs := by
      have h0 := Int.emod_nonneg (c k) hl
      have h1 := Int.emod_lt (c k) hl
      omega
    have hlt : ∑ m, (c' m).natAbs < μ := by
      rw [← hμ]
      refine Finset.sum_lt_sum (fun m _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩
      · by_cases hm : m = k
        · rw [hm, hc'k]
          exact (hmod.trans_le hle).le
        · rw [hc'm m hm]
      · rw [hc'k]
        exact hmod.trans_le hle
    have hXc' : (X * (1 + N)) *ᵥ c' = 0 := by
      rw [hc', Matrix.mulVec_mulVec, Matrix.mul_assoc, hTT, Matrix.mul_one, hXc]
    obtain ⟨E, Y', hE⟩ := ih _ hlt c' rfl (X * (1 + N)) ((1 - N) * Y) hc'0 hXc'
    refine ⟨(1 + N) * E, Y', ?_⟩
    simp only [Matrix.mul_assoc] at hE ⊢
    rw [hE, ← Matrix.mul_assoc (1 + N), hTT, Matrix.one_mul]
  · push Not at hpair
    obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    have hzero : ∀ m, m ≠ k → c m = 0 := fun m hm => by
      by_contra h
      exact hk (hpair m k hm h)
    have hcol : ∀ i, X i k = 0 := by
      intro i
      have h := congrFun hXc i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
      rw [Finset.sum_eq_single k (fun m _ hm => by rw [hzero m hm, mul_zero])
        (fun h => absurd (Finset.mem_univ k) h)] at h
      exact (mul_eq_zero.1 h).resolve_right hk
    refine ⟨Matrix.of fun m m' => if m = k.succAbove m' then 1 else 0,
      Matrix.of fun m' j => Y (k.succAbove m') j, ?_⟩
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Fin.sum_univ_succAbove _ k, hcol i, zero_mul, zero_add]

/-- Integral rank factorization: an integer matrix factors through `ℤⁿ` with `n` at most
its rational rank. -/
theorem exists_integer_factorization [Fintype J] (M : Matrix I J ℤ) :
    ∃ n : ℕ, n ≤ (M.map (fun a => (a : ℚ))).rank ∧
      ∃ (X : Matrix I (Fin n) ℤ) (Y : Matrix (Fin n) J ℤ), X * Y = M := by
  let P : ℕ → Prop := fun n => ∃ (X : Matrix I (Fin n) ℤ) (Y : Matrix (Fin n) J ℤ)
    (Z : Matrix J (Fin n) ℤ), X * Y = M ∧ M * Z = X
  have hP : ∃ n, P n := by
    let e := Fintype.equivFin J
    refine ⟨Fintype.card J, M.submatrix id e.symm,
      Matrix.of fun k j => if e.symm k = j then 1 else 0,
      Matrix.of fun j k => if j = e.symm k then 1 else 0, ?_, ?_⟩
    · ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.of_apply, mul_ite,
        mul_one, mul_zero]
      rw [e.symm.sum_comp (fun j' => if j' = j then M i j' else 0)]
      simp
    · ext i k
      simp [Matrix.mul_apply]
  have key : ∀ n, P n → (∀ m < n, ¬ P m) → n ≤ (M.map (fun a => (a : ℚ))).rank := by
    rintro n ⟨X, Y, Z, hXY, hMZ⟩ hmin
    have hind : ∀ c : Fin n → ℤ, X *ᵥ c = 0 → c = 0 := by
      intro c hc
      by_contra hc0
      cases n with
      | zero => exact hc0 (funext fun i => i.elim0)
      | succ n' =>
        obtain ⟨E, Y', hE⟩ := exists_narrow_factor X Y c hc0 hc
        exact hmin n' (Nat.lt_succ_self n')
          ⟨X * E, Y', Z * E, by rw [hE, hXY], by rw [← Matrix.mul_assoc, hMZ]⟩
    have hlin : LinearIndependent ℚ (X.map (fun a => (a : ℚ))).col := by
      rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
      intro g hg
      have hXg : X *ᵥ g = 0 := by
        funext i
        have h := congrFun hg i
        simp only [Finset.sum_apply, zsmul_eq_mul, Pi.zero_apply] at h
        have h' : ((∑ k, X i k * g k : ℤ) : ℚ) = 0 := by
          push_cast
          rw [← h]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        exact_mod_cast h'
      exact congrFun (hind g hXg)
    have hmap : X.map (fun a => (a : ℚ)) =
        M.map (fun a => (a : ℚ)) * Z.map (fun a => (a : ℚ)) := by
      ext i k
      simp only [Matrix.map_apply, Matrix.mul_apply, ← hMZ]
      push_cast
      rfl
    calc n = (X.map (fun a => (a : ℚ))).rank := by
          rw [← Matrix.finrank_span_range_col, finrank_span_eq_card hlin, Fintype.card_fin]
      _ ≤ (M.map (fun a => (a : ℚ))).rank := by
          rw [hmap]
          exact Matrix.rank_mul_le_left _ _
  obtain ⟨X, Y, Z, hXY, -⟩ := Nat.find_spec hP
  exact ⟨Nat.find hP, key _ (Nat.find_spec hP) (fun m hm => Nat.find_min hP hm), X, Y, hXY⟩

end Factor

/-! ### Theorem 7.1 from Theorem 1.2 -/

/-- Roots of unity do not vanish. -/
theorem unitRoot_ne_zero (a : ℕ) (m : ℤ) : unitRoot a m ≠ 0 := Complex.exp_ne_zero _

/-- When `a` is even and `b` is odd, the root of unity `exp (2πi b m / a)` determines the
parity of `m`. -/
theorem parity_of_unitRoot_eq {a b : ℕ} (ha : a ≠ 0) (h2a : 2 ∣ a) (hb : Odd b) {m m' : ℤ}
    (h : unitRoot a (b * m) = unitRoot a (b * m')) : m % 2 = m' % 2 := by
  have hdiv : (a : ℤ) ∣ b * m - b * m' := by
    rw [← unitRoot_eq_one_iff ha]
    have hsum := unitRoot_add a (b * m - b * m') (b * m')
    rw [sub_add_cancel, h] at hsum
    exact mul_right_cancel₀ (unitRoot_ne_zero a _) (hsum.symm.trans (one_mul _).symm)
  have h2a' : (2 : ℤ) ∣ (a : ℤ) := by exact_mod_cast h2a
  have h2 : (2 : ℤ) ∣ b * (m - m') := by
    rw [mul_sub]
    exact h2a'.trans hdiv
  obtain ⟨c, hc⟩ := hb
  have hsplit : (b : ℤ) * (m - m') = 2 * (c * (m - m')) + (m - m') := by
    rw [hc]
    push_cast
    ring
  rw [hsplit] at h2
  generalize c * (m - m') = z at h2
  omega

section Lift

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
/-- With labels `b Xᵢ` and `Yⱼ` reduced modulo `a`, the dot product pairing takes the value
`exp (2πi b (XY)ᵢⱼ / a)`. -/
theorem dotPairing_labels {n a : ℕ} [NeZero a] (b : ℕ) (X : Matrix I (Fin n) ℤ)
    (Y : Matrix (Fin n) J ℤ) (φ : I → Fin n → ZMod a) (ψ : J → Fin n → ZMod a)
    (hφ : ∀ i l, φ i l = ((b * X i l : ℤ) : ZMod a)) (hψ : ∀ j l, ψ j l = ((Y l j : ℤ) : ZMod a))
    (i : I) (j : J) : dotPairing a n (φ i) (ψ j) = unitRoot a (b * (X * Y) i j) := by
  unfold dotPairing dot
  rw [← zchar_intCast]
  congr 1
  simp only [hφ, hψ, Matrix.mul_apply, Int.cast_mul, Int.cast_sum, Int.cast_natCast,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- Theorem 7.1 follows from Theorem 1.2. -/
theorem integerLift_of_duality : duality → integerLift := by
  intro hdual ρ hρ hρ1
  obtain ⟨C, hC, hD⟩ := duality_extended hdual
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 / ρ ≤ N := ⟨⌈2 / ρ⌉₊, Nat.le_ceil _⟩
  have hh1 : 1 ≤ bits (2 / ρ) := by
    have h21 := bits_two_pow 1
    norm_num at h21
    rw [← h21]
    exact bits_le_bits two_pos (by rw [le_div_iff₀ hρ]; linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 * (((2 : ℝ) ^ N) ^ C) ^ 2 * (N * bits (2 / ρ)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  refine ⟨1 / (K + 1), one_div_pos.2 (by linarith), ?_⟩
  intro I J _ _ p r M u hu hcorr ⟨s, t, hagree⟩
  -- Integral rank factorization `M = X Y` through `ℤⁿ` with `n` at most the rank.
  obtain ⟨n, hn, X, Y, hXY⟩ := exists_integer_factorization M
  -- A nonzero frequency `k / 2^N` with bias at least `ρ / 2`.
  have hQρ : 2 ≤ ((2 ^ N : ℕ) : ℝ) * ρ := by
    have h2N : (N : ℝ) < 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
    rw [div_le_iff₀ hρ] at hN
    push_cast
    nlinarith
  have hagree' : ρ ≤ ∑ i, ∑ j, if M i j - s i - t j = 0 then p.mass i * r.mass j else 0 := by
    refine hagree.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hiff : M i j - s i - t j = 0 ↔ M i j = s i + t j := by omega
    simp only [hiff]
  obtain ⟨k, hk1, hkQ, hbias⟩ :=
    exists_frequency p r (fun i j => M i j - s i - t j) hρ hQρ hagree'
  -- Lowest terms `k / 2^N = b / a` with `a` even and `b` odd.
  obtain ⟨v, b, hb, hkvb⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  have hvN : v < N := by
    have h1 : 2 ^ v < 2 ^ N :=
      calc 2 ^ v ≤ 2 ^ v * b := Nat.le_mul_of_pos_right _ hb.pos
        _ = k := hkvb.symm
        _ < 2 ^ N := hkQ
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h1
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = 2 ^ (N - v) := ⟨_, rfl⟩
  have : NeZero a := ⟨by rw [ha]; positivity⟩
  have ha2 : 2 ≤ a := by
    rw [ha]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (N - v) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2a : 2 ∣ a := by
    rw [ha]
    exact dvd_pow_self 2 (by omega)
  have hka : k * a = b * 2 ^ N := by
    rw [hkvb, ha, mul_comm (2 ^ v) b, mul_assoc, ← pow_add, Nat.add_sub_of_le hvN.le]
  -- Offsets become weights; labels are `b Xᵢ` and `Yⱼ` modulo `a`.
  let f : I → ℂ := fun i => unitRoot (2 ^ N) (-(k * s i))
  let g : J → ℂ := fun j => unitRoot (2 ^ N) (-(k * t j))
  let φ : I → Fin n → ZMod a := fun i l => ((b * X i l : ℤ) : ZMod a)
  let ψ : J → Fin n → ZMod a := fun j l => ((Y l j : ℤ) : ZMod a)
  have hlab : ∀ i j, dotPairing a n (φ i) (ψ j) = unitRoot a (b * M i j) := fun i j => by
    rw [← hXY]
    exact dotPairing_labels b X Y φ ψ (fun _ _ => rfl) (fun _ _ => rfl) i j
  have hbias' : ρ / 2 ≤
      ‖∑ i, ∑ j, (p.mass i : ℂ) * r.mass j * f i * g j * dotPairing a n (φ i) (ψ j)‖ := by
    refine hbias.trans (le_of_eq (congrArg _ ?_))
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hlab, ← unitRoot_rescale (by positivity) (NeZero.ne a) hka]
    have hsplit : unitRoot (2 ^ N) (k * (M i j - s i - t j)) =
        unitRoot (2 ^ N) (k * M i j) * unitRoot (2 ^ N) (-(k * s i)) *
          unitRoot (2 ^ N) (-(k * t j)) := by
      rw [← unitRoot_add, ← unitRoot_add]
      congr 1
      ring
    rw [hsplit]
    ring
  -- Theorem 1.2 for the dot product modulo `a` on the image laws.
  have hkill : ∀ x : Fin n → ZMod a, a • x = 0 := by
    intro x
    funext l
    simp
  obtain ⟨H, K', x₀, y₀, hx₀, hy₀, hconst⟩ := hD a ha2 (Fin n → ZMod a) (Fin n → ZMod a)
    hkill le_rfl (dotPairing a n) (perfect_dotPairing a n) (imageLaw p φ) (imageLaw r ψ)
    (pushWeight p φ f) (pushWeight r ψ g) (bits (2 / ρ))
    (norm_pushWeight_le p φ f fun _ => (norm_unitRoot _ _).le)
    (norm_pushWeight_le r ψ g fun _ => (norm_unitRoot _ _).le) hh1 (by
      rw [bias_push, two_rpow_neg_bits (by positivity), inv_div]
      exact hbias')
  rw [cosetMass_imageLaw] at hx₀ hy₀
  -- The preimage rectangle has constant parity, so its product mass is at most `2^(-u)`.
  have hu2 := parity_rectangle_bound p r M hcorr (fun i => φ i - x₀ ∈ H)
    (fun j => ψ j - y₀ ∈ K') hx₀ hy₀ (by
      intro i i' j j' hi hi' hj hj'
      have e := (hconst (φ i) (ψ j) hi hj).trans (hconst (φ i') (ψ j') hi' hj').symm
      rw [hlab, hlab] at e
      exact parity_of_unitRoot_eq (NeZero.ne a) h2a hb e)
  -- Arithmetic: `u ≤ 2 a^C √(n log a ⋅ log (2/ρ))` and `n` is at most the rank.
  have hcardF : ((Fintype.card (Fin n → ZMod a) : ℕ) : ℝ) = (2 : ℝ) ^ ((N - v) * n) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ha]
    push_cast
    rw [← pow_mul]
  have hbitsF : bits (Fintype.card (Fin n → ZMod a)) ≤ N * n := by
    rw [hcardF, bits_two_pow]
    exact_mod_cast Nat.mul_le_mul_right n (Nat.sub_le N v)
  have hbits0 : 0 ≤ bits (Fintype.card (Fin n → ZMod a)) := by
    rw [hcardF, bits_two_pow]
    positivity
  have haC : (a : ℝ) ^ C ≤ ((2 : ℝ) ^ N) ^ C := by
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)
    rw [ha]
    push_cast
    exact pow_le_pow_right₀ one_le_two (Nat.sub_le N v)
  have haC0 : 0 ≤ (a : ℝ) ^ C := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsq : Real.sqrt (bits (Fintype.card (Fin n → ZMod a)) * bits (2 / ρ)) ^ 2 =
      bits (Fintype.card (Fin n → ZMod a)) * bits (2 / ρ) :=
    Real.sq_sqrt (mul_nonneg hbits0 (by linarith))
  have hu_sq : u ^ 2 ≤ K * n := by
    have h1 : ((a : ℝ) ^ C) ^ 2 ≤ (((2 : ℝ) ^ N) ^ C) ^ 2 := pow_le_pow_left₀ haC0 haC 2
    have h2 : bits (Fintype.card (Fin n → ZMod a)) * bits (2 / ρ) ≤ N * n * bits (2 / ρ) :=
      mul_le_mul_of_nonneg_right hbitsF (by linarith)
    calc u ^ 2 ≤ (2 * ((a : ℝ) ^ C *
          Real.sqrt (bits (Fintype.card (Fin n → ZMod a)) * bits (2 / ρ)))) ^ 2 :=
          pow_le_pow_left₀ hu.le hu2 2
      _ = 4 * ((a : ℝ) ^ C) ^ 2 * (bits (Fintype.card (Fin n → ZMod a)) * bits (2 / ρ)) := by
          rw [mul_pow, mul_pow, hsq]
          ring
      _ ≤ 4 * (((2 : ℝ) ^ N) ^ C) ^ 2 * (N * n * bits (2 / ρ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
            (mul_nonneg hbits0 (by linarith)) (by positivity)
      _ = K * n := by
          rw [hK]
          ring
  have hrank : (n : ℝ) ≤ (M.map (fun a => (a : ℚ))).rank := by exact_mod_cast hn
  have bound : (1 / (K + 1)) * u ^ 2 ≤ (n : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact bound.trans hrank

end Lift

end ApproximateDuality
