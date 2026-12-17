module

public import ADNoiseProofs
public import ADExamples
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Ordinary inputs for the noise statements

Closed witnesses for the claims of `ApproximateDuality.lean`, one theorem `xyz_verified_input` per
claim. Each universal clause is applied to concrete inputs with all its hypotheses proved.
The proofs `modulus_applied` and `crossover_applied` use the second clauses at the
exponents supplied by the respective theorems. The data
reuse the shared examples: the fair bit and the fixed character, the uniform bit
`Examples.bit` and the `1/4`-biased bit `Dependent.quarterBit`. -/

public section

namespace ApproximateDuality.NoiseExamples

/-- **Weights.** The fair bit and the fixed character `Y = 1` meet both hypotheses. -/
theorem weights_verified_input :
    let χ (x y : ZMod 2) : ℂ := if x * y = 0 then 1 else -1
    let f (x : ZMod 2) : ℂ := if x = 0 then 1 else -1
    let g (_ : ZMod 2) : ℂ := 1
    perfect χ ∧ (∀ x, ‖f x‖ ≤ 1) ∧ (∀ y, ‖g y‖ ≤ 1) ∧
      ‖∑ x, ∑ y, (fairBit.mass x : ℂ) * fixedChar.mass y * f x * g y * χ x y‖ = 1 ∧
      rectangle fairBit fixedChar χ 1 ∧
      (∀ (L : ℝ) (H K : AddSubgroup (ZMod 2)) (x₀ y₀ : ZMod 2),
        (2 : ℝ) ^ (-L) ≤ cosetMass fairBit H x₀ → 0 < cosetMass fixedChar K y₀ →
        (∀ z w, z - x₀ ∈ H → w - y₀ ∈ K → χ z w = χ x₀ y₀) → 1 ≤ L) :=
  Noise.weights_verified fairBit fixedChar fairBit_mass fixedChar_mass

/-- **Modulus.** The first clause at `m = 3`, `d = 2`. The hypotheses of the second
clause do not involve the exponent `C`. They hold together at
`m = 3`, `d = 1` for the uniform laws, unit weights and `h = n = log 3`: the phase
`exp (2πi xy / 3)` has bias exactly `1/3 = 2^{-n}`. -/
theorem modulus_verified_input :
    ((∀ x : Fin 2 → ZMod 3, (3 : ℕ) • x = 0) ∧
      bits (Fintype.card (Fin 2 → ZMod 3)) = ((2 : ℕ) : ℝ) * bits ((3 : ℕ) : ℝ)) ∧
    let χ : (Fin 1 → ZMod 3) → (Fin 1 → ZMod 3) → ℂ := fun x y =>
      Complex.exp (2 * Real.pi * Complex.I * ((dot x y).val : ℂ) / ((3 : ℕ) : ℂ))
    let n : ℝ := ((1 : ℕ) : ℝ) * bits ((3 : ℕ) : ℝ)
    let p : Law (Fin 1 → ZMod 3) := uniformLaw Finset.univ Finset.univ_nonempty
    let r : Law (Fin 1 → ZMod 3) := uniformLaw Finset.univ Finset.univ_nonempty
    let f : (Fin 1 → ZMod 3) → ℂ := fun _ => 1
    let g : (Fin 1 → ZMod 3) → ℂ := fun _ => 1
    let h : ℝ := n
    2 ≤ (3 : ℕ) ∧ (∀ x, ‖f x‖ ≤ 1) ∧ (∀ y, ‖g y‖ ≤ 1) ∧ 0 ≤ h ∧ h ≤ n ∧
      (h < 1 → (∀ x, f x = 1) ∧ ∀ y, g y = 1) ∧
      (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * χ x y‖ := by
  refine ⟨Noise.modulus_verified.1 3 2, ?_⟩
  intro χ n p r f g h
  have hh : h = bits 3 := by simp [h, n]
  have hp : ∀ x, (p.mass x : ℂ) = 1 / 3 := fun x => by simp [p, uniformLaw_mass]
  have hr : ∀ y, (r.mass y : ℂ) = 1 / 3 := fun y => by simp [r, uniformLaw_mass]
  have hχ : ∀ a b : ZMod 3, χ (fun _ => a) (fun _ => b) = ZMod.stdAddChar (a * b) :=
    fun a b => by simp [χ, dot, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have hre : ∀ F : (Fin 1 → ZMod 3) → ℂ, ∑ x, F x = ∑ a : ZMod 3, F fun _ => a := fun F =>
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 3)) _ _ fun x =>
      congrArg F (funext fun i => congrArg x (Subsingleton.elim i _))
  have hs : ∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * χ x y = 1 / 3 := by
    simp only [hre, hp, hr, hχ, f, g, mul_one, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar 3)]
    simp [ZMod.card]
  have h3 : 1 ≤ bits 3 := one_le_bits (by norm_num)
  refine ⟨by norm_num, fun _ => by simp [f], fun _ => by simp [g], by rw [hh]; linarith, le_rfl,
    fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
  rw [hs, hh, two_rpow_neg_bits (by norm_num)]
  norm_num

/-- On the ternary line the bias threshold gives constant dot product at loss `3^C log₂ 3`. -/
theorem modulus_applied :
    let p : Law (Fin 1 → ZMod 3) := uniformLaw Finset.univ Finset.univ_nonempty
    ∃ C : ℝ, 1 ≤ C ∧ rectangle p p dot ((3 : ℝ) ^ C * bits 3) := by
  intro p
  obtain ⟨C, hC, bound⟩ := Noise.modulus_verified.2
  obtain ⟨hm, hf, hg, h0, hn, hu, hb⟩ := modulus_verified_input.2
  have h := bound 3 1 hm p p (fun _ => 1) (fun _ => 1)
    (((1 : ℕ) : ℝ) * bits ((3 : ℕ) : ℝ)) hf hg h0 hn hu hb
  refine ⟨C, hC, ?_⟩
  simpa only [Nat.cast_ofNat, Nat.cast_one, one_mul, ← sq,
    Real.sqrt_sq (bits_nonneg (by norm_num : (1 : ℝ) ≤ 3))] using h

/-- **Crossover.** The first clause uses the uniform law on `Fin 1 → ZMod 2`. The last
hypothesis of the second clause involves the unknown exponent `C`.
With `h = 0` all ordinary hypotheses hold together for every `C`. On `Fin 2 → ZMod 2` with the
sign pairing, the uniform laws on the lines `x 1 = 0` and `y 0 = 0` annihilate each other, so
the unit weights have bias one. -/
theorem crossover_verified_input :
    (∀ x, cosetMass Examples.bit ⊥ x = (2 : ℝ) ^ (-bits (Fintype.card (Fin 1 → ZMod 2)))) ∧
    let p : Law (Fin 2 → ZMod 2) := uniformLaw (Finset.univ.filter fun x => x 1 = 0)
      (Finset.filter_nonempty_iff.2 ⟨0, Finset.mem_univ _, rfl⟩)
    let r : Law (Fin 2 → ZMod 2) := uniformLaw (Finset.univ.filter fun y => y 0 = 0)
      (Finset.filter_nonempty_iff.2 ⟨0, Finset.mem_univ _, rfl⟩)
    let f : (Fin 2 → ZMod 2) → ℂ := fun _ => 1
    let g : (Fin 2 → ZMod 2) → ℂ := fun _ => 1
    let h : ℝ := 0
    let n := bits (Fintype.card (Fin 2 → ZMod 2))
    2 ≤ (2 : ℕ) ∧ (∀ x : Fin 2 → ZMod 2, (2 : ℕ) • x = 0) ∧ perfect (signPairing 2) ∧
      (∀ x, ‖f x‖ ≤ 1) ∧ (∀ y, ‖g y‖ ≤ 1) ∧ 0 ≤ h ∧
      (h < 1 → (∀ x, f x = 1) ∧ ∀ y, g y = 1) ∧
      (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * signPairing 2 x y‖ ∧
      ∀ C : ℝ, ((2 : ℕ) : ℝ) ^ (2 * C) * h < n := by
  refine ⟨Noise.crossover_verified.1 _ Examples.bit fun x => by simp [Examples.bit_mass], ?_⟩
  intro p r f g h n
  have hterm : ∀ x y, (p.mass x : ℂ) * r.mass y * f x * g y * signPairing 2 x y =
      (p.mass x : ℂ) * r.mass y := by
    intro x y
    by_cases hx : x 1 = 0
    · by_cases hy : y 0 = 0
      · have hd : dot x y = 0 := by simp [dot, Fin.sum_univ_two, hx, hy]
        simp [f, g, signPairing, (binarySign_eq_one_iff _).2 hd]
      · have hr : r.mass y = 0 := by simp [r, uniformLaw_mass, hy]
        simp [hr]
    · have hp : p.mass x = 0 := by simp [p, uniformLaw_mass, hx]
      simp [hp]
  have hs : ∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * signPairing 2 x y = 1 := by
    simp only [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, p.total,
      r.total]
    simp
  refine ⟨le_rfl, two_nsmul_binary, perfect_signPairing 2, fun _ => by simp [f],
    fun _ => by simp [g], le_rfl, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, by rw [hs]; simp [h],
    fun C => ?_⟩
  simp only [h, n, mul_zero, bits_card_binary]
  norm_num

/-- For the two orthogonal binary lines, the loss is zero, below the two-bit point bound. -/
theorem crossover_applied :
    let p : Law (Fin 2 → ZMod 2) := uniformLaw (Finset.univ.filter fun x => x 1 = 0)
      (Finset.filter_nonempty_iff.2 ⟨0, Finset.mem_univ _, rfl⟩)
    let r : Law (Fin 2 → ZMod 2) := uniformLaw (Finset.univ.filter fun y => y 0 = 0)
      (Finset.filter_nonempty_iff.2 ⟨0, Finset.mem_univ _, rfl⟩)
    (0 : ℝ) < bits (Fintype.card (Fin 2 → ZMod 2)) ∧ rectangle p r (signPairing 2) 0 := by
  intro p r
  obtain ⟨C, _, bound⟩ := Noise.crossover_verified.2
  obtain ⟨hq, kill, he, hf, hg, h0, hu, hb, hc⟩ := crossover_verified_input.2
  have h := bound 2 hq _ _ kill (signPairing 2) he p r (fun _ => 1) (fun _ => 1) 0
    hf hg h0 hu hb (hc C)
  simpa only [mul_zero, Real.sqrt_zero] using h

/-- **Independent addition.** Unconditionally, three independent `1/4`-biased bits, the
coordinates of a product law. Conditionally, `A = B = S` is a `1/4`-biased bit and `C` an
independent one: `A` and `B` are dependent, but independent given `S`. -/
theorem independentAddition_verified_input :
    (let P := Dependent.quarterBit.prod (Dependent.quarterBit.prod Dependent.quarterBit)
    let A := fun ω : ZMod 2 × ZMod 2 × ZMod 2 => ω.1
    let B := fun ω : ZMod 2 × ZMod 2 × ZMod 2 => ω.2.1
    let C := fun ω : ZMod 2 × ZMod 2 × ZMod 2 => ω.2.2
    let H := fun X : ZMod 2 × ZMod 2 × ZMod 2 → ZMod 2 =>
      recordEntropy P (fun ω ω' => X ω = X ω')
    H (fun ω => A ω + B ω + C ω) - H (fun ω => A ω + B ω) ≤
      H (fun ω => A ω + C ω) - H A) ∧
    (let P := Dependent.quarterBit.prod Dependent.quarterBit
    let A := fun ω : ZMod 2 × ZMod 2 => ω.1
    let B := fun ω : ZMod 2 × ZMod 2 => ω.1
    let C := fun ω : ZMod 2 × ZMod 2 => ω.2
    let S := fun ω : ZMod 2 × ZMod 2 => ω.1
    let HS := fun X : ZMod 2 × ZMod 2 → ZMod 2 =>
      recordEntropy P (fun ω ω' => X ω = X ω' ∧ S ω = S ω') -
        recordEntropy P (fun ω ω' => S ω = S ω')
    HS (fun ω => A ω + B ω + C ω) - HS (fun ω => A ω + B ω) ≤
      HS (fun ω => A ω + C ω) - HS A) :=
  ⟨Noise.independentAddition_verified.1 (ZMod 2 × ZMod 2 × ZMod 2) (ZMod 2)
      (Dependent.quarterBit.prod (Dependent.quarterBit.prod Dependent.quarterBit))
      (fun ω => ω.1) (fun ω => ω.2.1) (fun ω => ω.2.2) (fun a b c => by
        have h2 (F : ZMod 2 → ℝ) : ∑ x, F x = F 0 + F 1 := Fin.sum_univ_two F
        rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
          rcases zmod_two_eq_zero_or_one c with rfl | rfl <;>
          simp only [Fintype.sum_prod_type, h2] <;>
          norm_num +decide [Law.prod, Dependent.quarterBit]),
    Noise.independentAddition_verified.2 (ZMod 2 × ZMod 2) (ZMod 2) (ZMod 2)
      (Dependent.quarterBit.prod Dependent.quarterBit)
      (fun ω => ω.1) (fun ω => ω.1) (fun ω => ω.2) (fun ω => ω.1) (fun a b c s => by
        have h2 (F : ZMod 2 → ℝ) : ∑ x, F x = F 0 + F 1 := Fin.sum_univ_two F
        rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
          rcases zmod_two_eq_zero_or_one c with rfl | rfl <;>
          rcases zmod_two_eq_zero_or_one s with rfl | rfl <;>
          simp only [Fintype.sum_prod_type, h2] <;>
          norm_num +decide [Law.prod, Dependent.quarterBit])⟩

/-- **Dilate.** Both clauses for copies of the uniform law on `{0, 1} ⊂ ZMod 3`, on which doubling
is a nontrivial automorphism: three independent copies are the coordinates of a product law,
and so are two. -/
theorem dilate_verified_input :
    let ν : Law (ZMod 3) := uniformLaw {0, 1} (Finset.insert_nonempty 0 {1})
    (let P := (ν.prod ν).prod ν
    let A := fun ω : (ZMod 3 × ZMod 3) × ZMod 3 => ω.1.1
    let B := fun ω : (ZMod 3 × ZMod 3) × ZMod 3 => ω.1.2
    let C := fun ω : (ZMod 3 × ZMod 3) × ZMod 3 => ω.2
    let H := fun X : (ZMod 3 × ZMod 3) × ZMod 3 → ZMod 3 =>
      recordEntropy P (fun ω ω' => X ω = X ω')
    let Δ := differenceEntropy ν - quotientEntropy ν ⊥
    H (fun ω => A ω - 2 • B ω) + H C ≤ H (fun ω => A ω - B ω - C ω) + H (fun ω => C ω - B ω) ∧
      H (fun ω => A ω - B ω - C ω) + H (fun ω => C ω - B ω) ≤
        2 * quotientEntropy ν ⊥ + 3 * Δ) ∧
    (let P := ν.prod ν
    let A := fun ω : ZMod 3 × ZMod 3 => ω.1
    let B := fun ω : ZMod 3 × ZMod 3 => ω.2
    recordEntropy P (fun ω ω' => A ω - 2 • B ω = A ω' - 2 • B ω') ≤
      quotientEntropy ν ⊥ + 3 * (differenceEntropy ν - quotientEntropy ν ⊥)) :=
  ⟨Noise.dilate_verified.1 ((ZMod 3 × ZMod 3) × ZMod 3) (ZMod 3)
      (((uniformLaw {0, 1} (Finset.insert_nonempty 0 {1})).prod
        (uniformLaw {0, 1} (Finset.insert_nonempty 0 {1}))).prod
        (uniformLaw {0, 1} (Finset.insert_nonempty 0 {1})))
      (uniformLaw {0, 1} (Finset.insert_nonempty 0 {1}))
      (fun ω => ω.1.1) (fun ω => ω.1.2) (fun ω => ω.2) (fun a b c => by
        rw [Fintype.sum_eq_single ((a, b), c)]
        · rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
          rfl
        · rintro ⟨⟨x, y⟩, z⟩ hne
          exact ite_eq_right fun ⟨h1, h2, h3⟩ => hne (by subst h1 h2 h3; rfl)),
    Noise.dilate_verified.2 (ZMod 3 × ZMod 3) (ZMod 3)
      ((uniformLaw {0, 1} (Finset.insert_nonempty 0 {1})).prod
        (uniformLaw {0, 1} (Finset.insert_nonempty 0 {1})))
      (uniformLaw {0, 1} (Finset.insert_nonempty 0 {1}))
      (fun ω => ω.1) (fun ω => ω.2) (fun a b => by
        rw [Fintype.sum_eq_single (a, b)]
        · rw [ite_eq_left ⟨rfl, rfl⟩]
          rfl
        · rintro ⟨x, y⟩ hne
          exact ite_eq_right fun ⟨h1, h2⟩ => hne (by subst h1 h2; rfl))⟩

open Classical in
/-- `blockReturn` is the conditioned law of `blocks` and `digits`: the differences of the listed
entries, conditioned on a zero sum. -/
theorem blockReturn_mass {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ} (p : Fin k → Law G)
    (a : ℕ) (w : Fin (2 * a * k + (a * k + a * k)) → G) :
    (blockReturn p a).mass w =
      (if ∑ i, w i = 0 then
        ∏ i, ∑ x, (blockLaws p a i).mass x * (blockLaws p a i).mass (x - w i) else 0) /
        ∑ w : Fin (2 * a * k + (a * k + a * k)) → G, if ∑ i, w i = 0 then
          ∏ i, ∑ x, (blockLaws p a i).mass x * (blockLaws p a i).mass (x - w i) else 0 := by
  have ht := (blockReturn p a).total
  simp only [blockReturn, returnLaw_mass, ← Finset.sum_div, productMass_eq,
    differenceLaw_mass] at ht
  rw [(div_eq_one_iff_eq (returnMass_difference_pos _).ne').mp ht, blockReturn, returnLaw_mass,
    productMass_eq]
  simp only [differenceLaw_mass]

/-- **Blocks.** All clauses for `a = k = 1` and the list of one `1/4`-biased bit, whose last two
sums are dependent given the return (`Dependent.return_last_two_dependent`); the conditioned law
is `blockReturn`. The statement decides events about a general group classically, and so does
the specialization to `ZMod 2`. -/
theorem blocks_verified_input :
    letI : DecidableEq (ZMod 2) := Classical.decEq _
    let p (_ : Fin 1) : Law (ZMod 2) := Dependent.quarterBit
    let L : Fin (2 * 1 * 1 + (1 * 1 + 1 * 1)) → Law (ZMod 2) :=
      Fin.append (fun i : Fin (2 * 1 * 1) => p i.modNat)
        (Fin.append (fun i : Fin (1 * 1) => p i.modNat) (fun i : Fin (1 * 1) => p i.modNat))
    let D := fun (i : Fin (2 * 1 * 1 + (1 * 1 + 1 * 1))) (z : ZMod 2) =>
      ∑ x, (L i).mass x * (L i).mass (x - z)
    let E := ∑ w : Fin (2 * 1 * 1 + (1 * 1 + 1 * 1)) → ZMod 2,
      if ∑ i, w i = 0 then ∏ i, D i (w i) else 0
    let d := -bits (∑ z, repeatedMass p (4 * 1) z ^ 2)
    let da := -bits (∑ z, repeatedMass p 1 z ^ 2)
    let e := d - da
    let P := blockReturn p 1
    let Z := fun (w : Fin (2 * 1 * 1 + (1 * 1 + 1 * 1)) → ZMod 2) (i : Fin (2 * 1 * 1)) =>
      w (Fin.castAdd (1 * 1 + 1 * 1) i)
    let Y₁ := fun w : (Fin (2 * 1 * 1 + (1 * 1 + 1 * 1)) → ZMod 2) =>
      ∑ i : Fin (1 * 1), w (Fin.natAdd (2 * 1 * 1) (Fin.castAdd (1 * 1) i))
    let Y₂ := fun w : Fin (2 * 1 * 1 + (1 * 1 + 1 * 1)) → ZMod 2 =>
      ∑ i : Fin (1 * 1), w (Fin.natAdd (2 * 1 * 1) (Fin.natAdd (1 * 1) i))
    let S := fun w : (Fin (2 * 1 * 1 + (1 * 1 + 1 * 1)) → ZMod 2) => ∑ i, Z w i
    let H := fun X : (Fin (2 * 1 * 1 + (1 * 1 + 1 * 1)) → ZMod 2) → ZMod 2 =>
      recordEntropy P (fun w w' => X w = X w')
    let H₁₂ := recordEntropy P (fun w w' => Y₁ w = Y₁ w' ∧ Y₂ w = Y₂ w')
    let H₁S := recordEntropy P (fun w w' => Y₁ w = Y₁ w' ∧ S w = S w')
    let I := H Y₁ + H Y₂ - H₁₂
    E = (2 : ℝ) ^ (-d) ∧
    (∀ w, 0 < P.mass w → Y₁ w + Y₂ w = -S w) ∧
    (∀ z y₁ y₂ s,
      (∑ w, if Z w = z ∧ Y₁ w = y₁ ∧ Y₂ w = y₂ ∧ S w = s then P.mass w else 0) *
          (∑ w, if S w = s then P.mass w else 0) =
        (∑ w, if Z w = z ∧ S w = s then P.mass w else 0) *
          (∑ w, if Y₁ w = y₁ ∧ Y₂ w = y₂ ∧ S w = s then P.mass w else 0)) ∧
    (∀ y₁ y₂, (∑ w, if Y₁ w = y₁ ∧ Y₂ w = y₂ then P.mass w else 0) ≤ (2 : ℝ) ^ (d - 3 * da)) ∧
    2 * d - 3 * e ≤ H₁₂ ∧ d - 3 * e ≤ H₁S - H S ∧ d - 3 * e ≤ H Y₁ ∧ d - 3 * e ≤ H Y₂ ∧
    I ≤ 3 * e ∧
    ∀ ν : ZMod 2 → Law (ZMod 2),
      (∀ s y, (ν s).mass y * (∑ w, if S w = s then P.mass w else 0) =
        ∑ w, if Y₁ w = y ∧ S w = s then P.mass w else 0) →
      ∑ s, (∑ w, if S w = s then P.mass w else 0) *
          (differenceEntropy (ν s) - quotientEntropy (ν s) ⊥) ≤
        6 * I + 4 * H S - 2 * H Y₁ - 2 * H Y₂ ∧
      6 * I + 4 * H S - 2 * H Y₁ - 2 * H Y₂ ≤ 18 * e :=
  Noise.blocks_verified (ZMod 2) 1 1 (fun _ => Dependent.quarterBit)
    (blockReturn (fun _ => Dependent.quarterBit) 1)
    (blockReturn_mass (fun _ => Dependent.quarterBit) 1)

/-- **Digits.** The return of `blocks_verified_input` and the form `T = Z₀ + 2 Z₁` with the
coefficients `1, 2 < q = 3`, which have two binary digits. -/
theorem digits_verified_input :
    let p (_ : Fin 1) : Law (ZMod 2) := Dependent.quarterBit
    let d := -bits (∑ z, repeatedMass p (4 * 1) z ^ 2)
    let e := d - -bits (∑ z, repeatedMass p 1 z ^ 2)
    let P := blockReturn p 1
    let Z := fun (w : Fin (2 * 1 * 1 + (1 * 1 + 1 * 1)) → ZMod 2) (i : Fin (2 * 1 * 1)) =>
      w (Fin.castAdd (1 * 1 + 1 * 1) i)
    let Y₁ := fun w : (Fin (2 * 1 * 1 + (1 * 1 + 1 * 1)) → ZMod 2) =>
      ∑ i : Fin (1 * 1), w (Fin.natAdd (2 * 1 * 1) (Fin.castAdd (1 * 1) i))
    let S := fun w : (Fin (2 * 1 * 1 + (1 * 1 + 1 * 1)) → ZMod 2) => ∑ i, Z w i
    let HS := fun X : ((Fin (2 * 1 * 1 + (1 * 1 + 1 * 1)) → ZMod 2) → ZMod 2) =>
      recordEntropy P (fun w w' => X w = X w' ∧ S w = S w') -
        recordEntropy P (fun w w' => S w = S w')
    let c : (Fin (2 * 1 * 1) → Fin 3) := ![1, 2]
    let T := fun w : (Fin (2 * 1 * 1 + (1 * 1 + 1 * 1)) → ZMod 2) =>
      ∑ i, (c i).val • Z w i
    HS T ≤ HS (fun w => T w + Y₁ w) ∧
      HS (fun w => T w + Y₁ w) ≤ d + 57 * Nat.clog 2 3 * e :=
  Noise.digits_verified (ZMod 2) 1 1 (fun _ => Dependent.quarterBit)
    (blockReturn (fun _ => Dependent.quarterBit) 1)
    (blockReturn_mass (fun _ => Dependent.quarterBit) 1) 3 ![1, 2]

/-- The non-product example uses a difference that can take both values. -/
theorem dependent_verified_input :
    ∃ p : Law (ZMod 2), p.mass 1 = 1 / 4 ∧
      (∑ x, p.mass x * p.mass (x - 1)) = 3 / 8 := by
  obtain ⟨p, hp, h⟩ := Noise.dependent_verified
  exact ⟨p, hp, h.1.2⟩

end ApproximateDuality.NoiseExamples
