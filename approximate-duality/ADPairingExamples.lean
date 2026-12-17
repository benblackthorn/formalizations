module

public import ADPairingProofs
public import ADExamples

/-! # Ordinary inputs for the pairing claims of Sections 3.1 and 5

Non-vacuity witnesses for the statements of `ApproximateDuality.lean`.

* The claims `slopeImage`, `slopeEntropy`, `moments` and `lengthad`: the theorem
  `*_verified` itself is applied to concrete data through all leading binders, and through the
  binders of each clause of a top-level conjunction.
* The claims `binaryShortcut`, `jensen`, `descent`, `nearUnit` and `weightedSmall` have
  ordinary hypotheses after the leading constants that hold together at one concrete
  input. Where a hypothesis involves an unknown absolute constant, the input is given for every
  value of that constant.

The inputs are the fair bit `fairBit` on `ZMod 2` and its square `pairLaw fairBit fairBit` on
`ZMod 2 × ZMod 2`, the bit pairing with the fixed character and the weight `(-1)^x` of
`ADWeights`, the point mass at zero, and the cube `Fin N → ZMod 2` with the sign pairing. -/

public section
noncomputable section

namespace ApproximateDuality.PairingExamples

/-- A law with all masses `1/|G|` has slope at least `α` for every `α ≤ 1`: a coset of index `r`
has mass exactly `1/r ≤ r^(-α)`. -/
theorem slope_of_uniform {G : Type} [Fintype G] [AddCommGroup G] (p : Law G)
    (hp : ∀ x, p.mass x = (Fintype.card G : ℝ)⁻¹) {α : ℝ} (hα : α ≤ 1)
    (A : AddSubgroup G) (x : G) : cosetMass p A x ≤ (A.index : ℝ) ^ (-α) := by
  have hmul : (Nat.card A : ℝ) * A.index = Nat.card G := by exact_mod_cast A.card_mul_index
  have hA : (0 : ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  have hi : (1 : ℝ) ≤ A.index := by exact_mod_cast AddSubgroup.index_pos (H := A)
  rw [cosetMass_translate]
  simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
  rw [← hmul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hi (by linarith)

/-- Against the point mass at zero on the dual side every law has unweighted bias one, since the
trivial character takes the value one. -/
theorem bias_zero_right {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]
    {e : G → D → ℂ} (he : perfect e) (p : Law G) (r : Law D) (hr0 : r.mass 0 = 1)
    (hr : ∀ y, y ≠ 0 → r.mass y = 0) :
    ∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * e x y = 1 := by
  have h : ∀ x, ∑ y, (p.mass x : ℂ) * r.mass y * e x y = p.mass x := by
    intro x
    rw [Finset.sum_eq_single 0 (fun y _ hy => by rw [hr y hy]; simp)
      (fun h => absurd (Finset.mem_univ 0) h), hr0, he.zero_right]
    simp
  simp only [h]
  exact_mod_cast p.total

/-- `slope-image` for the first projection `ZMod 2 × ZMod 2 → ZMod 2` and the uniform law on the
square: the coset of the trivial subgroup through `0` pulls back to the kernel coset through
`(0, 1)` with the same index, and the image law has slope at least `1/2`. -/
theorem slopeImage_verified_input :
    (cosetMass (imageLaw (pairLaw fairBit fairBit) (AddMonoidHom.fst (ZMod 2) (ZMod 2))) ⊥
        (AddMonoidHom.fst (ZMod 2) (ZMod 2) (0, 1)) =
      cosetMass (pairLaw fairBit fairBit)
        ((⊥ : AddSubgroup (ZMod 2)).comap (AddMonoidHom.fst (ZMod 2) (ZMod 2))) (0, 1) ∧
      ((⊥ : AddSubgroup (ZMod 2)).comap (AddMonoidHom.fst (ZMod 2) (ZMod 2))).index =
        (⊥ : AddSubgroup (ZMod 2)).index) ∧
    cosetMass (imageLaw (pairLaw fairBit fairBit) (AddMonoidHom.fst (ZMod 2) (ZMod 2))) ⊥ 1 ≤
      ((⊥ : AddSubgroup (ZMod 2)).index : ℝ) ^ (-(1 / 2 : ℝ)) :=
  ⟨(Pairing.slopeImage_verified (ZMod 2 × ZMod 2) (ZMod 2) (AddMonoidHom.fst (ZMod 2) (ZMod 2))
      Prod.fst_surjective (pairLaw fairBit fairBit)
      (imageLaw (pairLaw fairBit fairBit) (AddMonoidHom.fst (ZMod 2) (ZMod 2)))
      (imageLaw_mass _ _)).1 ⊥ (0, 1),
    (Pairing.slopeImage_verified (ZMod 2 × ZMod 2) (ZMod 2) (AddMonoidHom.fst (ZMod 2) (ZMod 2))
      Prod.fst_surjective (pairLaw fairBit fairBit)
      (imageLaw (pairLaw fairBit fairBit) (AddMonoidHom.fst (ZMod 2) (ZMod 2)))
      (imageLaw_mass _ _)).2 (1 / 2) (by norm_num) (by norm_num)
      (slope_of_uniform _ (fun x => by
        rw [pairLaw_mass, fairBit_mass, fairBit_mass, Fintype.card_prod, ZMod.card]
        norm_num) (by norm_num)) ⊥ 1⟩

/-- `slope-entropy` for the uniform law on `ZMod 2 × ZMod 2` with slope `1/2`, tested on the
kernel of the first projection, a subgroup of order two. -/
theorem slopeEntropy_verified_input :
    1 / 2 * (bits (Fintype.card (ZMod 2 × ZMod 2)) -
        logSize (AddMonoidHom.fst (ZMod 2) (ZMod 2)).ker) ≤
      collision (pairLaw fairBit fairBit) (AddMonoidHom.fst (ZMod 2) (ZMod 2)).ker :=
  Pairing.slopeEntropy_verified (ZMod 2 × ZMod 2) (pairLaw fairBit fairBit) (1 / 2)
    (by norm_num) (by norm_num)
    (slope_of_uniform _ (fun x => by
      rw [pairLaw_mass, fairBit_mass, fairBit_mass, Fintype.card_prod, ZMod.card]
      norm_num) (by norm_num))
    (AddMonoidHom.fst (ZMod 2) (ZMod 2)).ker

/-- `moments` for two fair bits with the bit pairing, the weights `f(x) = (-1)^x` and `g = 1`,
and `a = b = 2`. -/
theorem moments_verified_input :
    let n := bits (Fintype.card (ZMod 2))
    let β := ‖∑ x, ∑ y, (fairBit.mass x : ℂ) * fairBit.mass y * binarySign x * 1 *
      bitPairing x y‖
    let H₂X := -bits (∑ z, sumMass (fun _ : Fin 2 => fairBit) z ^ 2)
    let H₂Y := -bits (∑ w, sumMass (fun _ : Fin 2 => fairBit) w ^ 2)
    let lawA : (ZMod 2 → ℝ) := fun z =>
      ∑ x, sumMass (fun _ : Fin (2 / 2) => fairBit) x *
        sumMass (fun _ : Fin (2 / 2) => fairBit) (x - z)
    let lawB : (ZMod 2 → ℝ) := fun w =>
      ∑ y, sumMass (fun _ : Fin (2 / 2) => fairBit) y *
        sumMass (fun _ : Fin (2 / 2) => fairBit) (y - w)
    let EχAB : ℂ := ∑ z, ∑ w, (lawA z : ℂ) * lawB w * bitPairing z w
    EχAB = ((‖EχAB‖ : ℝ) : ℂ) ∧ β ^ (2 * 2) ≤ ‖EχAB‖ ∧
      ‖EχAB‖ ≤ (2 : ℝ) ^ ((n - H₂X - H₂Y) / 2) :=
  Pairing.moments_verified (ZMod 2) (ZMod 2) bitPairing perfect_bitPairing fairBit fairBit
    binarySign (fun _ => 1) (fun x => (norm_binarySign x).le) (fun _ => by simp) 2 2 two_pos
    even_two two_pos even_two

/-- `lengthad` at `q = 2`, `C₀ = 0`, `h = 1` and `n = 1024`, where `α = 16/32 = 1/2` and the least
admissible even length is `t = 2 = q^C₀/α`. -/
theorem lengthad_verified_input :
    ((2 : ℕ) : ℝ) ≤ 3 * ((2 : ℕ) : ℝ) ^ (0 : ℝ) /
        (((2 : ℕ) : ℝ) ^ ((0 : ℝ) + 4) * Real.sqrt (1 / 1024)) ∧
      ((2 : ℕ) : ℝ) ≤ Real.sqrt (1024 / 1) / 4 ∧ 4 * (1 + 1) * ((2 : ℕ) : ℝ) ^ 2 ≤ 1024 / 2 :=
  Pairing.lengthad_verified 2 0 1 1024 le_rfl le_rfl le_rfl (by norm_num)
    (by
      rw [show Real.sqrt (1 / 1024 : ℝ) = 1 / 32 by
          rw [show (1 / 1024 : ℝ) = (1 / 32) ^ 2 by norm_num]
          exact Real.sqrt_sq (by norm_num),
        zero_add, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num)
    2 even_two
    (by
      rw [show Real.sqrt (1 / 1024 : ℝ) = 1 / 32 by
          rw [show (1 / 1024 : ℝ) = (1 / 32) ^ 2 by norm_num]
          exact Real.sqrt_sq (by norm_num),
        zero_add, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_zero]
      norm_num)
    (fun t' _ ht' => by
      rw [show Real.sqrt (1 / 1024 : ℝ) = 1 / 32 by
          rw [show (1 / 1024 : ℝ) = (1 / 32) ^ 2 by norm_num]
          exact Real.sqrt_sq (by norm_num),
        zero_add, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.rpow_zero] at ht'
      norm_num at ht'
      exact_mod_cast ht')

/-- The ordinary hypotheses of `binary-shortcut`, for every value of the constant `C'`: the
group `ZMod 2 × ZMod 2` is killed by two, its uniform law has slope at least `1/2`, and
`t = ⌈6 C' / (1/2)⌉` is long enough. -/
theorem binaryShortcut_verified_input : ∀ C' : ℝ, ∃ t : ℕ,
    (∀ x : ZMod 2 × ZMod 2, 2 • x = 0) ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
    (∀ (A : AddSubgroup (ZMod 2 × ZMod 2)) (x : ZMod 2 × ZMod 2),
      cosetMass (pairLaw fairBit fairBit) A x ≤ (A.index : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    6 * C' / (1 / 2) ≤ t := by
  intro C'
  exact
    ⟨⌈6 * C' / (1 / 2)⌉₊, by decide, by norm_num, by norm_num,
      slope_of_uniform _ (fun x => by
        rw [pairLaw_mass, fairBit_mass, fairBit_mass, Fintype.card_prod, ZMod.card]
        norm_num) (by norm_num),
      Nat.le_ceil _⟩

/-- The ordinary hypotheses of `jensen`, for every value of the constant `C₀`: two fair bits with
the bit pairing, the weights `(-1)^x` and `1`, slopes `1` and `1/2`, and the even lengths
`t₁ = t₂ = 2 ⌈2^C₀⌉`. -/
theorem jensen_verified_input : ∀ C₀ : ℝ, ∃ t₁ t₂ : ℕ,
    2 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, 2 • x = 0) ∧ perfect bitPairing ∧
    (∀ x, ‖binarySign x‖ ≤ 1) ∧ (∀ _y : ZMod 2, ‖(1 : ℂ)‖ ≤ 1) ∧
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
    (∀ (A : AddSubgroup (ZMod 2)) (x : ZMod 2),
      cosetMass fairBit A x ≤ (A.index : ℝ) ^ (-(1 : ℝ))) ∧
    (∀ (B : AddSubgroup (ZMod 2)) (y : ZMod 2),
      cosetMass fairBit B y ≤ (B.index : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    Even t₁ ∧ Even t₂ ∧ ((2 : ℕ) : ℝ) ^ C₀ / 1 ≤ t₁ ∧ ((2 : ℕ) : ℝ) ^ C₀ / (1 / 2) ≤ t₂ := by
  intro C₀
  have hu : ∀ x, fairBit.mass x = (Fintype.card (ZMod 2) : ℝ)⁻¹ := fun x => by
    rw [fairBit_mass, ZMod.card]
    norm_num
  have hx0 : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ C₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hc := Nat.le_ceil (((2 : ℕ) : ℝ) ^ C₀)
  refine ⟨2 * ⌈((2 : ℕ) : ℝ) ^ C₀⌉₊, 2 * ⌈((2 : ℕ) : ℝ) ^ C₀⌉₊, le_rfl, by decide,
    perfect_bitPairing, fun x => (norm_binarySign x).le, fun _ => by simp, zero_lt_one, le_rfl,
    by norm_num, by norm_num, slope_of_uniform _ hu le_rfl, slope_of_uniform _ hu (by norm_num),
    even_two_mul _, even_two_mul _, ?_, ?_⟩
  · rw [div_one]
    push_cast at hx0 hc ⊢
    linarith
  · rw [show ((2 : ℕ) : ℝ) ^ C₀ / (1 / 2) = 2 * ((2 : ℕ) : ℝ) ^ C₀ by ring]
    push_cast at hc ⊢
    linarith

/-- The ordinary hypotheses of `descent`, including those of the selection clause, for every value
of the constant `C₀`. The cube `Fin N → ZMod 2` with `N = 4^(⌈C₀⌉ + 5)` and the sign pairing
carries the uniform law and the point mass at zero, whose bias is one, so `h = 1` is allowed. Then
`h ≤ n = N` and `α = 2^(C₀+4) √(1/N) < 1`. -/
theorem descent_verified_input : ∀ C₀ : ℝ, ∃ N : ℕ,
    2 ≤ (2 : ℕ) ∧ (∀ x : Fin N → ZMod 2, 2 • x = 0) ∧ perfect (signPairing N) ∧
    (∀ _x : Fin N → ZMod 2, ‖(1 : ℂ)‖ ≤ 1) ∧ (∀ _y : Fin N → ZMod 2, ‖(1 : ℂ)‖ ≤ 1) ∧
    (1 : ℝ) ≤ 1 ∧
    (2 : ℝ) ^ (-(1 : ℝ)) ≤ ‖∑ x, ∑ y,
      ((uniformLaw (Finset.univ : Finset (Fin N → ZMod 2)) Finset.univ_nonempty).mass x : ℂ) *
        (uniformLaw {(0 : Fin N → ZMod 2)} (Finset.singleton_nonempty _)).mass y * 1 * 1 *
        signPairing N x y‖ ∧
    (1 : ℝ) ≤ bits (Fintype.card (Fin N → ZMod 2)) ∧
    ((2 : ℕ) : ℝ) ^ (C₀ + 4) * Real.sqrt (1 / bits (Fintype.card (Fin N → ZMod 2))) < 1 := by
  intro C₀
  refine ⟨(2 ^ (⌈C₀⌉₊ + 5)) ^ 2, le_rfl, two_nsmul_binary, perfect_signPairing _,
    fun _ => by simp, fun _ => by simp, le_rfl, ?_, ?_, ?_⟩
  · simp only [mul_one]
    rw [bias_zero_right (perfect_signPairing _) _ _ (by simp [uniformLaw_mass])
      (fun y hy => by simp [uniformLaw_mass, hy]), norm_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)
  · rw [bits_card_binary]
    push_cast
    exact one_le_pow₀ (one_le_pow₀ one_le_two)
  · rw [bits_card_binary]
    push_cast
    rw [← one_div_pow, Real.sqrt_sq (by positivity), mul_one_div, div_lt_one (by positivity),
      ← Real.rpow_natCast, Real.rpow_lt_rpow_left_iff one_lt_two]
    push_cast
    linarith [Nat.le_ceil C₀]

/-- The ordinary hypotheses of `near-unit` with the fair bit, the point mass at zero and the bit
pairing, whose unweighted bias is one. At `h = 0` the hypotheses of the equality clause hold at
`x = 0`, `x' = 1`, `y = y' = 0`, where the pairing is indeed constant. The same input also meets
the hypotheses at `h = 1/2`. -/
theorem nearUnit_verified_input :
    2 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, 2 • x = 0) ∧ perfect bitPairing ∧
    ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ bits (Fintype.card (ZMod 2)) ∧
      (2 : ℝ) ^ (-(0 : ℝ)) ≤ ‖∑ x, ∑ y, (fairBit.mass x : ℂ) *
        (uniformLaw {(0 : ZMod 2)} (Finset.singleton_nonempty _)).mass y * bitPairing x y‖ ∧
      0 < fairBit.mass 0 ∧ 0 < fairBit.mass 1 ∧
      0 < (uniformLaw {(0 : ZMod 2)} (Finset.singleton_nonempty _)).mass 0 ∧
      bitPairing 0 0 = bitPairing 1 0) ∧
    ((0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 / 2 : ℝ) ≤ bits (Fintype.card (ZMod 2)) ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖∑ x, ∑ y, (fairBit.mass x : ℂ) *
        (uniformLaw {(0 : ZMod 2)} (Finset.singleton_nonempty _)).mass y * bitPairing x y‖) := by
  have hb : ‖∑ x, ∑ y, (fairBit.mass x : ℂ) *
      (uniformLaw {(0 : ZMod 2)} (Finset.singleton_nonempty _)).mass y * bitPairing x y‖ = 1 := by
    rw [bias_zero_right perfect_bitPairing _ _ (by simp [uniformLaw_mass])
      (fun y hy => by simp [uniformLaw_mass, hy]), norm_one]
  have hn : bits (Fintype.card (ZMod 2)) = 1 := by rw [ZMod.card, Nat.cast_ofNat, bits_two]
  refine ⟨le_rfl, by decide, perfect_bitPairing, ⟨le_rfl, zero_lt_one, by rw [hn]; norm_num,
    by rw [hb, neg_zero, Real.rpow_zero], by rw [fairBit_mass]; norm_num,
    by rw [fairBit_mass]; norm_num, by simp [uniformLaw_mass], by simp [bitPairing]⟩,
    by norm_num, by norm_num, by rw [hn]; norm_num, ?_⟩
  rw [hb]
  exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)

/-- The ordinary hypotheses of `weighted-small` with the fair bit, the fixed character, the bit
pairing and the weights `f(x) = (-1)^x`, `g = 1` of `ADWeights`, whose weighted bias is one. Both
clauses are met: `h = 1` for the first and `h = 1/2` for the second. -/
theorem weightedSmall_verified_input :
    2 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, 2 • x = 0) ∧ perfect bitPairing ∧
    (∀ x, ‖binarySign x‖ ≤ 1) ∧ (∀ _y : ZMod 2, ‖(1 : ℂ)‖ ≤ 1) ∧
    ((2 : ℝ) ^ (-(1 : ℝ)) ≤ ‖∑ x, ∑ y, (fairBit.mass x : ℂ) * fixedChar.mass y *
        binarySign x * 1 * bitPairing x y‖ ∧ (1 : ℝ) ≤ 1) ∧
    ((2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖∑ x, ∑ y, (fairBit.mass x : ℂ) * fixedChar.mass y *
        binarySign x * 1 * bitPairing x y‖ ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) := by
  have hb : ‖∑ x, ∑ y, (fairBit.mass x : ℂ) * fixedChar.mass y * binarySign x * 1 *
      bitPairing x y‖ = 1 := fairBit_bias
  refine ⟨le_rfl, by decide, perfect_bitPairing, fun x => (norm_binarySign x).le,
    fun _ => by simp, ⟨?_, le_rfl⟩, ⟨?_, by norm_num, by norm_num⟩⟩ <;>
  · rw [hb]
    exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)

/-- On the uniform binary square the shortcut gives at least three halves of a bit. -/
theorem binaryShortcut_applied :
    ∃ t : ℕ, 0 < t ∧ 3 / 2 ≤
      -bits (∑ z, sumMass (fun _ : Fin t => pairLaw fairBit fairBit) z ^ 2) := by
  obtain ⟨C, hC, bound⟩ := Pairing.binaryShortcut_verified
  obtain ⟨t, kill, ha, ha', hs, ht⟩ := binaryShortcut_verified_input C
  have h := bound (ZMod 2 × ZMod 2) kill (pairLaw fairBit fairBit) (1 / 2) ha ha' hs t ht
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_ofNat,
    bits_mul_pos two_pos two_pos, bits_two] at h
  exact ⟨t, by exact_mod_cast (show (0 : ℝ) < t by linarith), by linarith⟩

/-- The two even lengths for slopes one and one half give the bounds on the weighted bit bias. -/
theorem jensen_applied :
    ∃ t₁ t₂ : ℕ, Even t₁ ∧ Even t₂ ∧
      let β := ‖∑ x, ∑ y, (fairBit.mass x : ℂ) * fairBit.mass y * binarySign x * 1 *
        bitPairing x y‖
      let D (t : ℕ) (z : ZMod 2) := ∑ x, sumMass (fun _ : Fin (t / 2) => fairBit) x *
        sumMass (fun _ : Fin (t / 2) => fairBit) (x - z)
      let b := ∑ z, ∑ w, (D t₁ z : ℂ) * D t₂ w * bitPairing z w
      b = (‖b‖ : ℂ) ∧ β ^ (t₁ * t₂) ≤ ‖b‖ ∧ ‖b‖ ≤ (2 : ℝ) ^ (-(1 : ℝ) / 4) := by
  obtain ⟨C, _, bound⟩ := Pairing.jensen_verified
  obtain ⟨a, b, hq, kill, he, hf, hg, hx, hx', hy, hy', hp, hr, ha, hb, ht, hu⟩ :=
    jensen_verified_input C
  have h := bound 2 hq (ZMod 2) (ZMod 2) kill bitPairing he fairBit fairBit binarySign
    (fun _ => 1) hf hg 1 (1 / 2) hx hx' hy hy' hp hr a b ha hb ht hu
  rw [ZMod.card, Nat.cast_ofNat, bits_two] at h
  exact ⟨a, b, ha, hb, h⟩

/-- On a uniform cube against a point mass, the selected cosets meet the mass bounds,
the quotient has at most half the original log size and the rectangle has the stated cost. -/
theorem descent_applied :
    ∃ (C₀ C₃ : ℝ) (N : ℕ), 0 ≤ C₀ ∧ 1 ≤ C₃ ∧
      let n := bits (Fintype.card (Fin N → ZMod 2))
      let α := ((2 : ℕ) : ℝ) ^ (C₀ + 4) * Real.sqrt (1 / n)
      let p := uniformLaw (Finset.univ : Finset (Fin N → ZMod 2)) Finset.univ_nonempty
      let r := uniformLaw {(0 : Fin N → ZMod 2)} (Finset.singleton_nonempty _)
      1 ≤ n ∧ α < 1 ∧
      (∃ (U V : AddSubgroup (Fin N → ZMod 2)) (x y : Fin N → ZMod 2),
        (2 : ℝ) ^ (-(1 + 3 + α * n)) ≤ cosetMass p U x ∧
        (2 : ℝ) ^ (-(1 + 3 + α * n)) ≤ cosetMass r V y ∧
        ∃ (G : Type) (_ : Fintype G) (_ : AddCommGroup G) (π : U →+ G),
          Function.Surjective π ∧ (∀ z : U, π z = 0 ↔ ∀ w : V, signPairing N z w = 1) ∧
          bits (Fintype.card G) ≤ n / 2) ∧
      rectangle p r (signPairing N) ((2 : ℝ) ^ C₃ * Real.sqrt n) := by
  obtain ⟨C₀, hC₀, C₃, hC₃, bound⟩ := Pairing.descent_verified
  obtain ⟨N, hq, kill, he, hf, hg, hh, hb, hn, ha⟩ := descent_verified_input C₀
  obtain ⟨select, cost⟩ := bound 2 hq _ _ kill (signPairing N) he
    (uniformLaw Finset.univ Finset.univ_nonempty) (uniformLaw {0} (Finset.singleton_nonempty _))
    (fun _ => 1) (fun _ => 1) 1 hf hg hh hb
  obtain ⟨U, V, x, y, _, _, hU, hV, _, _, _, _, _, quotient⟩ := select hn ha
  obtain ⟨G, _, iG, _, aG, _, π, _, _, _, _, _, _, hπ, _, hk, _, _, _, _, _, _, _, _, _, _,
    half⟩ := quotient
  refine ⟨C₀, C₃, N, hC₀, hC₃, hn, ha, ⟨U, V, x, y, hU, hV, G, iG, aG, π, hπ, hk, half⟩, ?_⟩
  simpa only [Nat.cast_ofNat, mul_one] using cost

/-- Bias one gives equality on the support and rectangles at zero and half a bit. -/
theorem nearUnit_applied :
    ∃ C : ℝ, 1 ≤ C ∧
      let r := uniformLaw {(0 : ZMod 2)} (Finset.singleton_nonempty _)
      bitPairing 0 0 = bitPairing 1 0 ∧ rectangle fairBit r bitPairing 0 ∧
      rectangle fairBit r bitPairing ((2 : ℝ) ^ C * Real.sqrt (1 / 2)) := by
  obtain ⟨C, hC, bound⟩ := Pairing.nearUnit_verified
  obtain ⟨hq, kill, he, ⟨h0, h1, hn, hb, hx, hx', hy, _⟩, h0', h1', hn', hb'⟩ :=
    nearUnit_verified_input
  have useBit := bound 2 hq (ZMod 2) (ZMod 2) kill bitPairing he fairBit
    (uniformLaw {0} (Finset.singleton_nonempty _))
  obtain ⟨eq, rect⟩ := useBit 0 h0 h1 hn hb
  refine ⟨C, hC, eq rfl 0 1 0 0 hx hx' hy hy, ?_, ?_⟩
  · simpa using rect
  · simpa only [ZMod.card, Nat.cast_ofNat, bits_two, one_mul] using
      (useBit (1 / 2) h0' h1' hn' hb').2

/-- Both costs for the same signed weight and fixed character, at one bit and half a bit. -/
theorem weightedSmall_applied :
    ∃ C : ℝ, 1 ≤ C ∧ rectangle fairBit fixedChar bitPairing ((2 : ℝ) ^ C) ∧
      rectangle fairBit fixedChar bitPairing (2 * ((2 : ℝ) ^ C * Real.sqrt (1 / 2)) + 1) := by
  obtain ⟨C, hC, bound⟩ := Pairing.weightedSmall_verified
  obtain ⟨hq, kill, he, hf, hg, ⟨hb, hh⟩, hb', h0, h1⟩ := weightedSmall_verified_input
  have useBit := bound 2 hq (ZMod 2) (ZMod 2) kill bitPairing he fairBit fixedChar
    binarySign (fun _ => 1)
  refine ⟨C, hC, ?_, ?_⟩
  · simpa only [ZMod.card, Nat.cast_ofNat, bits_two, one_mul, Real.sqrt_one, mul_one] using
      (useBit 1 hf hg hb).1 hh
  · simpa only [ZMod.card, Nat.cast_ofNat, bits_two, one_mul] using
      (useBit (1 / 2) hf hg hb').2 h0 h1

end ApproximateDuality.PairingExamples
