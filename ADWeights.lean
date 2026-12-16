module

public import ADResults

/-! # Weights, the modulus form and the crossover (main §1)

Three remarks after Theorem 1.2 (`duality`).

* `weights`: the restriction `f = g = 1` for `h < 1` matters. A fair bit `X`, the fixed
  nontrivial character `Y = 1` and the weights `f(x) = (-1)^x`, `g = 1` give weighted bias one,
  yet every constant rectangle loses a bit on the first side. Hence `duality` without the
  restriction fails at `h = 0` for every exponent (`weights_restriction_needed`).
* `modulus`: the group of vectors modulo `m` is killed by `m` and has log order `d log m`.
* `crossover`: when `q^{2C} h < n` the loss `q^C √(nh)` of Theorem 1.2 is below `n`, the
  cost of retaining one most likely point from a uniform law.

The estimate follows from `duality_holds`. -/

public section
noncomputable section

namespace ApproximateDuality

open Classical

/-! ## The restriction on weights -/

section Weights

/-- The pairing `(x, y) ↦ (-1)^(xy)` of a bit with the characters of `ZMod 2`. -/
@[expose] def bitPairing (x y : ZMod 2) : ℂ := binarySign (x * y)

/-- The bit pairing is perfect. -/
theorem perfect_bitPairing : perfect bitPairing := by
  refine ⟨fun x y => norm_binarySign _, fun x x' y => ?_, fun x y y' => ?_,
    fun x hx => ?_, fun y hy => ?_⟩
  · simp only [bitPairing, add_mul, binarySign_add]
  · simp only [bitPairing, mul_add, binarySign_add]
  · have h := hx 1
    rwa [bitPairing, mul_one, binarySign_eq_one_iff] at h
  · have h := hy 1
    rwa [bitPairing, one_mul, binarySign_eq_one_iff] at h

/-- A fair bit. -/
@[expose] def fairBit : Law (ZMod 2) := uniformLaw Finset.univ Finset.univ_nonempty

/-- The law of the fixed nontrivial character `Y = 1`. -/
@[expose] def fixedChar : Law (ZMod 2) := uniformLaw {1} (Finset.singleton_nonempty 1)

/-- Each value of the fair bit has probability one half. -/
theorem fairBit_mass (x : ZMod 2) : fairBit.mass x = 1 / 2 := by
  rw [fairBit, uniformLaw_mass, ite_eq_left (Finset.mem_univ x), Finset.card_univ, ZMod.card]
  norm_num

/-- The fixed character takes the value `1` with probability one. -/
theorem fixedChar_mass (y : ZMod 2) : fixedChar.mass y = if y = 1 then 1 else 0 := by
  simp only [fixedChar, uniformLaw_mass, Finset.mem_singleton, Finset.card_singleton,
    Nat.cast_one, inv_one]

/-- A binary sign squares to one. -/
theorem binarySign_mul_self (a : ZMod 2) : binarySign a * binarySign a = 1 := by
  have ha : a + a = 0 := by rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> decide
  rw [← binarySign_add, ha, binarySign_eq_one_iff]

/-- With the weights `f(x) = (-1)^x` and `g = 1` the weighted bias is one. -/
theorem fairBit_bias :
    ‖∑ x, ∑ y, (fairBit.mass x : ℂ) * fixedChar.mass y * binarySign x * (fun _ => (1 : ℂ)) y *
      bitPairing x y‖ = 1 := by
  have hterm : ∀ x : ZMod 2, ∑ y, (fairBit.mass x : ℂ) * fixedChar.mass y * binarySign x *
      (fun _ => (1 : ℂ)) y * bitPairing x y = 1 / 2 := by
    intro x
    rw [Finset.sum_eq_single (1 : ZMod 2)]
    · rw [fairBit_mass, fixedChar_mass, ite_eq_left rfl, bitPairing, mul_one, mul_one,
        mul_assoc, binarySign_mul_self]
      push_cast
      ring
    · intro y _ hy
      rw [fixedChar_mass, ite_eq_right hy]
      push_cast
      ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_const, Finset.card_univ, ZMod.card]
  norm_num

/-- A constant rectangle with positive mass on the character side keeps only one point on the
bit side, hence mass exactly one half. -/
theorem fairBit_first_side {H K : AddSubgroup (ZMod 2)} {x₀ y₀ : ZMod 2}
    (hK : 0 < cosetMass fixedChar K y₀)
    (hc : ∀ z w, z - x₀ ∈ H → w - y₀ ∈ K → bitPairing z w = bitPairing x₀ y₀) :
    cosetMass fairBit H x₀ = 1 / 2 := by
  have h1 : (1 : ZMod 2) - y₀ ∈ K := by
    by_contra hn
    have h0 : cosetMass fixedChar K y₀ = 0 := by
      unfold cosetMass
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw : w = 1
      · subst hw
        rw [ite_eq_right hn]
      · split_ifs
        · rw [fixedChar_mass, ite_eq_right hw]
        · rfl
    linarith
  have hpt : ∀ z, z - x₀ ∈ H → z = x₀ := by
    intro z hz
    have hz' := (hc z 1 hz h1).trans (hc x₀ 1 (by rw [sub_self]; exact H.zero_mem) h1).symm
    rw [bitPairing, bitPairing, mul_one, mul_one] at hz'
    exact binarySign_injective hz'
  unfold cosetMass
  rw [Finset.sum_eq_single x₀]
  · rw [ite_eq_left (by rw [sub_self]; exact H.zero_mem), fairBit_mass]
  · intro z _ hz
    rw [ite_eq_right fun h => hz (hpt z h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Constancy of the pairing costs at least a bit on the first side. -/
theorem fairBit_loss {L : ℝ} (hR : rectangle fairBit fixedChar bitPairing L) : 1 ≤ L := by
  obtain ⟨H, K, x₀, y₀, hp, hr, hc⟩ := hR
  rw [fairBit_first_side (lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hr) hc] at hp
  have h2 : (2 : ℝ) ^ (-L) ≤ (2 : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one]
    linarith
  rw [Real.rpow_le_rpow_left_iff one_lt_two] at h2
  linarith

/-- The least loss of a constant rectangle for the fair bit and the fixed character is exactly
one bit, so no rectangle has zero loss. -/
theorem fairBit_least_loss : IsLeast {L | rectangle fairBit fixedChar bitPairing L} 1 := by
  refine ⟨?_, fun L hL => fairBit_loss hL⟩
  have hb : bits (Fintype.card (ZMod 2)) = 1 := by
    rw [ZMod.card, Nat.cast_ofNat, bits_two]
  exact rectangle_point fairBit fixedChar bitPairing hb.le hb.le

/-- **The restriction on weights matters.** Theorem 1.2 without the clause `f = g = 1` for
`h < 1` fails for every exponent: at `q = 2`, `h = 0` the fair bit, the fixed character `Y = 1`
and the weights `f(x) = (-1)^x`, `g = 1` have weighted bias one, but no rectangle has zero
loss. -/
theorem weights_restriction_needed : ¬ ∃ C : ℝ, ∀ q : ℕ, 2 ≤ q →
    ∀ (F B : Type) [Fintype F] [Fintype B] [AddCommGroup F] [AddCommGroup B],
      (∀ x : F, q • x = 0) → ∀ e : F → B → ℂ, perfect e →
      ∀ (p : Law F) (r : Law B) (f : F → ℂ) (g : B → ℂ) (h : ℝ),
      let n := bits (Fintype.card F)
      (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) → 0 ≤ h → h ≤ n →
      (2 : ℝ) ^ (-h) ≤
        ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ →
      rectangle p r e ((q : ℝ) ^ C * Real.sqrt (n * h)) := by
  rintro ⟨C, hC⟩
  have hkill : ∀ x : ZMod 2, 2 • x = 0 := by decide
  have hR := hC 2 le_rfl (ZMod 2) (ZMod 2) hkill bitPairing perfect_bitPairing fairBit fixedChar
    binarySign (fun _ => 1) 0 (fun x => (norm_binarySign x).le) (fun _ => by simp) le_rfl
    (bits_nonneg (by rw [ZMod.card]; norm_num))
    (by rw [neg_zero, Real.rpow_zero, fairBit_bias])
  rw [mul_zero, Real.sqrt_zero, mul_zero] at hR
  have := fairBit_loss hR
  linarith

end Weights

/-! ## The dot product modulo `m` -/

section Modulus

variable {m d : ℕ}

/-- Vectors modulo `m` are killed by `m`. -/
theorem modulus_nsmul (x : Fin d → ZMod m) : m • x = 0 := by
  funext i
  simp [nsmul_eq_mul]

variable [NeZero m]

/-- The group `(ℤ/m)^d` has log order `n = d log m`. -/
theorem bits_card_modulus : bits (Fintype.card (Fin d → ZMod m)) = d * bits m := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, bits_pow]

end Modulus

/-- **The crossover** (main §1). With the exponent `C` of Theorem 1.2, whenever
`q^{2C} h < n` the theorem gives a constant rectangle at loss `q^C √(nh)` strictly below `n`,
the worst-case loss of retaining most likely points. The bound `h ≤ n` of Theorem 1.2 follows
from `q^{2C} h < n`. -/
@[expose] def crossover : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 2 ≤ q →
    ∀ (F B : Type) [Fintype F] [Fintype B] [AddCommGroup F] [AddCommGroup B],
      (∀ x : F, q • x = 0) → ∀ e : F → B → ℂ, perfect e →
      ∀ (p : Law F) (r : Law B) (f : F → ℂ) (g : B → ℂ) (h : ℝ),
      let n := bits (Fintype.card F)
      (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) → 0 ≤ h →
      (h < 1 → (∀ x, f x = 1) ∧ (∀ y, g y = 1)) →
      (2 : ℝ) ^ (-h) ≤
        ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ →
      (q : ℝ) ^ (2 * C) * h < n →
      (q : ℝ) ^ C * Real.sqrt (n * h) < n ∧
        rectangle p r e ((q : ℝ) ^ C * Real.sqrt (n * h))

/-- The crossover follows from Theorem 1.2 and the square-root comparison. -/
theorem crossover_of_duality : duality → crossover := by
  intro hdual
  obtain ⟨C, hC, hD⟩ := hdual
  refine ⟨C, hC, ?_⟩
  intro q hq F B _ _ _ _ hkill e he p r f g h n hf hg h0 hu hb hcut
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ (2 * C) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ q by omega)) (by linarith)
  have hhn : h ≤ n := (le_mul_of_one_le_left h0 hq1).trans hcut.le
  exact ⟨rectangle_crossover (by exact_mod_cast hq) h0 hcut,
    hD q hq F B hkill e he p r f g h hf hg h0 hhn hu hb⟩

/-- The crossover. -/
theorem crossover_holds : crossover := crossover_of_duality duality_holds

end ApproximateDuality
