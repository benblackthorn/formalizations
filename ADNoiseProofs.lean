module

public import ApproximateDuality
import ADExamples
import ADResults
import ADWeights
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Proofs of the statements in `ApproximateDuality`

Each claim `xyz` of `ApproximateDuality` is proved as `xyz_verified : xyz`, from the existing
proofs of the integrated modules:

* `weights`: `fairBit_bias`, `fairBit_least_loss` and `fairBit_first_side` (`ADWeights`);
* `modulus`: `duality_holds` with the standard character `ZMod.stdAddChar`;
* `crossover`: `crossover_holds` (`ADWeights`) and the uniform point mass;
* `independentAddition`: `ent_add_add_le` and the chain rule `ent_chain` (`ADNoise`);
* `dilate`: `dilate_recover`, `dilate_add` and `dilate` (`ADNoise`);
* `blocks`: `condIndep_of_factor`, `pushMass_blockReturn_pair_le_rpow` (`ADBlocks`),
  `blocks_noise` and `bsg` (`ADNoise`);
* `digits`: `digits` (`ADNoise`) with `block_indep` (`ADIndep`).

The conditioned law of the statements is identified with `blockReturn` (`eq_blockReturn`).
There the statements condition on the sum `S` of the first block, while the integrated proofs
condition on `Y₁ + Y₂`; the two agree up to sign almost surely (`blockReturn_support`). -/

public section
noncomputable section

namespace ApproximateDuality.Noise

open Classical

/-! ## Weights -/

/-- **Weights.** The fair bit, the fixed character `Y = 1`, the pairing `(-1)^(xy)` and the
weights `(-1)^x`, `1` have weighted bias one, and constancy costs exactly one bit on the first
side. -/
theorem weights_verified : weights := by
  intro p r hp hr χ f g
  obtain rfl : p = fairBit := Tuple.law_ext fun x => by rw [hp, fairBit_mass]
  obtain rfl : r = fixedChar := Tuple.law_ext fun y => by rw [hr, fixedChar_mass]
  have hχ : χ = bitPairing := by
    funext x y
    simp only [χ, bitPairing, binarySign_eq_ofReal]
    split_ifs <;> simp
  have hf : f = binarySign := by
    funext x
    simp only [f, binarySign_eq_ofReal]
    split_ifs <;> simp
  rw [hχ, hf]
  refine ⟨perfect_bitPairing, fun x => (norm_binarySign x).le, fun _ => by simp [g],
    fairBit_bias, fairBit_least_loss.1, fun L H K x₀ y₀ hL hK hc => ?_⟩
  rw [fairBit_first_side hK hc] at hL
  have h2 : (2 : ℝ) ^ (-L) ≤ (2 : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one]
    linarith
  rw [Real.rpow_le_rpow_left_iff one_lt_two] at h2
  exact neg_le_neg_iff.mp h2

/-! ## The dot product modulo `m` -/

/-- The character `exp (2πi t / m)` of `ZMod m` is Mathlib's standard character. -/
private theorem exp_eq_stdAddChar {m : ℕ} [NeZero m] (t : ZMod m) :
    Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) / m) = ZMod.stdAddChar t := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

/-- The pairing `χ(x, y) = exp (2πi x·y / m)` of `(ℤ/m)^d` with itself is perfect. -/
private theorem perfect_expDot (m d : ℕ) [NeZero m] :
    perfect (fun x y : Fin d → ZMod m =>
      Complex.exp (2 * Real.pi * Complex.I * ((dot x y).val : ℂ) / m)) := by
  simp only [exp_eq_stdAddChar]
  refine ⟨fun x y => ?_, fun x x' y => ?_, fun x y y' => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · simp [ZMod.stdAddChar_apply]
  · simp only [dot_add_left, AddChar.map_add_eq_mul]
  · simp only [dot_add_right, AddChar.map_add_eq_mul]
  · funext i
    have hi := hx (Pi.single i 1)
    simp only [dot_single_right] at hi
    exact ZMod.injective_stdAddChar (hi.trans (AddChar.map_zero_eq_one _).symm)
  · funext i
    have hi := hy (Pi.single i 1)
    simp only [dot_single_left] at hi
    exact ZMod.injective_stdAddChar (hi.trans (AddChar.map_zero_eq_one _).symm)

/-- **Modulus.** Theorem 1.2 (`duality_holds`) with `q = m` and the pairing
`exp (2πi x·y / m)`; a constant phase fixes the residue. -/
theorem modulus_verified : modulus := by
  refine ⟨fun m d _ => ⟨fun x => modulus_nsmul x, bits_card_modulus⟩, ?_⟩
  obtain ⟨C, hC, hD⟩ := duality_holds
  refine ⟨C, hC, ?_⟩
  intro m d _ hm2 χ n p r f g h hf hg h0 hhn hu hb
  have key := hD m hm2 (Fin d → ZMod m) (Fin d → ZMod m) (fun x => modulus_nsmul x) χ
    (perfect_expDot m d) p r f g h hf hg h0 (by rw [bits_card_modulus]; exact hhn) hu hb
  rw [bits_card_modulus] at key
  obtain ⟨H, K, x, y, hp, hr, hc⟩ := key
  refine ⟨H, K, x, y, hp, hr, fun z w hz hw => ?_⟩
  have hzw := hc z w hz hw
  simp only [χ, exp_eq_stdAddChar] at hzw
  exact ZMod.injective_stdAddChar hzw

/-! ## The crossover -/

/-- **Crossover.** The uniform law puts mass `2^{-n}` on every point, and the crossover
follows from Theorem 1.2 (`crossover_holds`). -/
theorem crossover_verified : crossover := by
  refine ⟨fun F _ _ p hp x => ?_, crossover_holds⟩
  have hc : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [cosetMass_bot, hp, two_rpow_neg_bits hc, one_div]

/-! ## Entropy from masses -/

section Entropy

variable {Ω : Type} [Fintype Ω]

/-- The joint entropy `H(X, S)` of the level sets is the entropy of the pair. -/
private theorem recordEntropy_and {α β : Type} (P : Law Ω) (X : Ω → α) (S : Ω → β) :
    recordEntropy P (fun ω ω' => X ω = X ω' ∧ S ω = S ω') = ent P (fun ω => (X ω, S ω)) := by
  rw [ent_eq_recordEntropy]
  simp only [Prod.mk.injEq]

/-- Congruence of `if` in the condition, for any decidability instances. -/
private theorem ite_iff {β : Type} {c d : Prop} {_ : Decidable c} {_ : Decidable d} (x y : β)
    (h : c ↔ d) : (if c then x else y) = if d then x else y := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left (h.1 hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt h.2 hc)]

/-- Probabilities of events that agree almost surely are equal. -/
private theorem sum_ite_congr_supp (P : Law Ω) (p q : Ω → Prop) {_ : DecidablePred p}
    {_ : DecidablePred q} (h : ∀ ω, 0 < P.mass ω → (p ω ↔ q ω)) :
    (∑ ω, if p ω then P.mass ω else 0) = ∑ ω, if q ω then P.mass ω else 0 := by
  refine Finset.sum_congr rfl fun ω _ => ?_
  rcases (P.nonneg ω).lt_or_eq with hω | hω
  · exact ite_iff _ _ (h ω hω)
  · rw [← hω]
    simp

/-- Conditional masses: `P(X = x | S = s) P(S = s) = P(X = x, S = s)`. -/
private theorem pmass_condLaw_mul {σ α : Type} [Fintype σ] [Fintype α] (P : Law Ω)
    (X : Ω → α) (S : Ω → σ) (x : α) (s : σ) :
    pmass (condLaw P S s).mass X x * pmass P.mass S s =
      ∑ ω, if X ω = x ∧ S ω = s then P.mass ω else 0 := by
  rw [mass_cond, pushMass_eq]
  simp only [Prod.mk.injEq]

/-- Image masses as probabilities of an equivalent event. -/
private theorem pushMass_eq_sum {Y : Type} [Fintype Y] (P : Law Ω) (f : Ω → Y) (y : Y)
    (q : Ω → Prop) [DecidablePred q] (h : ∀ ω, f ω = y ↔ q ω) :
    pushMass P f y = ∑ ω, if q ω then P.mass ω else 0 := by
  rw [pushMass_eq]
  exact Finset.sum_congr rfl fun ω _ => ite_iff _ _ (h ω)

variable {G : Type} [Fintype G] [AddCommGroup G]

omit [AddCommGroup G] in
/-- If the joint masses of `A, B, C` factor, their joint entropy is the sum of the entropies:
transfer to the product of the three image laws and use `ent_t123`. -/
private theorem ent_triple_of_factor (P : Law Ω) (A B C : Ω → G)
    (h : ∀ a b c, (∑ ω, if A ω = a ∧ B ω = b ∧ C ω = c then P.mass ω else 0) =
      pmass P.mass A a * pmass P.mass B b * pmass P.mass C c) :
    ent P (fun ω => (A ω, B ω, C ω)) = ent P A + ent P B + ent P C := by
  have h1 := ent_map P (((P.map A).prod (P.map B)).prod (P.map C)) (fun ω => ((A ω, B ω), C ω))
    (fun w => by
      obtain ⟨⟨a, b⟩, c⟩ := w
      show pmass P.mass A a * pmass P.mass B b * pmass P.mass C c = _
      rw [← h]
      exact Finset.sum_congr rfl fun ω _ => ite_iff _ _ (by simp only [Prod.mk.injEq, and_assoc]))
    (fun w : (G × G) × G => (w.1.1, w.1.2, w.2))
  have h2 := ent_t123 (P.map A) (P.map B) (P.map C) id id id
  rw [ent_eq_map P A, ent_eq_map P B, ent_eq_map P C]
  exact h1.trans h2

/-- Independent addition from factorized masses: `H(A+B+C) + H(A) ≤ H(A+B) + H(A+C)`, by
`ent_add_add_le`. -/
private theorem indep_add_ent (P : Law Ω) (A B C : Ω → G)
    (h : ∀ a b c, (∑ ω, if A ω = a ∧ B ω = b ∧ C ω = c then P.mass ω else 0) =
      pmass P.mass A a * pmass P.mass B b * pmass P.mass C c) :
    ent P (fun ω => A ω + B ω + C ω) + ent P A ≤
      ent P (fun ω => A ω + B ω) + ent P (fun ω => A ω + C ω) :=
  ent_add_add_le P A B C (ent_triple_of_factor P A B C h)

/-- Conditional independent addition: if `A, B, C` are conditionally independent given `S`,
then `H(A+B+C, S) - H(A+B, S) ≤ H(A+C, S) - H(A, S)`. Each conditional law satisfies the
unconditional estimate, and the chain rule averages it. -/
private theorem cond_indep_add {σ : Type} [Fintype σ] (P : Law Ω) (A B C : Ω → G) (S : Ω → σ)
    (h : ∀ a b c s, (∑ ω, if A ω = a ∧ B ω = b ∧ C ω = c ∧ S ω = s then P.mass ω else 0) *
        pmass P.mass S s ^ 2 =
      (∑ ω, if A ω = a ∧ S ω = s then P.mass ω else 0) *
        (∑ ω, if B ω = b ∧ S ω = s then P.mass ω else 0) *
        (∑ ω, if C ω = c ∧ S ω = s then P.mass ω else 0)) :
    ent P (fun ω => (A ω + B ω + C ω, S ω)) - ent P (fun ω => (A ω + B ω, S ω)) ≤
      ent P (fun ω => (A ω + C ω, S ω)) - ent P (fun ω => (A ω, S ω)) := by
  rw [ent_chain P _ S, ent_chain P _ S, ent_chain P _ S, ent_chain P A S]
  have key : ∀ s, pmass P.mass S s * ent (condLaw P S s) (fun ω => A ω + B ω + C ω) +
      pmass P.mass S s * ent (condLaw P S s) A ≤
      pmass P.mass S s * ent (condLaw P S s) (fun ω => A ω + B ω) +
        pmass P.mass S s * ent (condLaw P S s) (fun ω => A ω + C ω) := by
    intro s
    rcases (pmass_nonneg P S s).lt_or_eq with hs | hs
    · have hQ := indep_add_ent (condLaw P S s) A B C fun a b c => by
        have e3 : (∑ ω, if A ω = a ∧ B ω = b ∧ C ω = c then (condLaw P S s).mass ω else 0) *
            pmass P.mass S s =
            ∑ ω, if A ω = a ∧ B ω = b ∧ C ω = c ∧ S ω = s then P.mass ω else 0 := by
          have := pmass_condLaw_mul P (fun ω => (A ω, B ω, C ω)) S (a, b, c) s
          simpa only [pmass, Prod.mk.injEq, and_assoc] using this
        have eA := pmass_condLaw_mul P A S a s
        have eB := pmass_condLaw_mul P B S b s
        have eC := pmass_condLaw_mul P C S c s
        apply mul_right_cancel₀ (pow_ne_zero 3 hs.ne')
        calc (∑ ω, if A ω = a ∧ B ω = b ∧ C ω = c then (condLaw P S s).mass ω else 0) *
              pmass P.mass S s ^ 3
            = ((∑ ω, if A ω = a ∧ B ω = b ∧ C ω = c then (condLaw P S s).mass ω else 0) *
                pmass P.mass S s) * pmass P.mass S s ^ 2 := by ring
          _ = _ := by rw [e3, h a b c s, ← eA, ← eB, ← eC]; ring
      have := mul_le_mul_of_nonneg_left hQ hs.le
      linarith
    · rw [← hs]
      simp
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => key s
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  linarith

end Entropy

/-! ## Independent addition -/

/-- **Independent addition**, unconditionally (`ent_add_add_le`) and conditionally on `S`
(`ent_chain` applied to the conditional laws). -/
theorem independentAddition_verified : independentAddition := by
  refine ⟨fun Ω G _ _ _ P A B C h => ?_, fun Ω G σ _ _ _ _ P A B C S h => ?_⟩
  · intro H
    have hle := ent_add_add_le P A B C (ent_triple_of_factor P A B C h)
    show ent P (fun ω => A ω + B ω + C ω) - ent P (fun ω => A ω + B ω) ≤
      ent P (fun ω => A ω + C ω) - ent P A
    linarith
  · intro HS
    have hc := cond_indep_add P A B C S h
    simp only [HS]
    rw [recordEntropy_and P (fun ω => A ω + B ω + C ω) S,
      recordEntropy_and P (fun ω => A ω + B ω) S, recordEntropy_and P (fun ω => A ω + C ω) S,
      recordEntropy_and P A S]
    linarith

/-! ## The dilate inequality -/

section Dilate

variable {Ω G : Type} [Fintype Ω] [Fintype G]

/-- Entropies of functions of three independent copies are computed on the triple product. -/
private theorem ent_triple_copies {α : Type} (P : Law Ω) (ν : Law G) (A B C : Ω → G)
    (h : ∀ a b c, (∑ ω, if A ω = a ∧ B ω = b ∧ C ω = c then P.mass ω else 0) =
      ν.mass a * ν.mass b * ν.mass c) (X : (G × G) × G → α) :
    ent P (fun ω => X ((A ω, B ω), C ω)) = ent ((ν.prod ν).prod ν) X :=
  ent_map P _ (fun ω => ((A ω, B ω), C ω)) (fun w => by
    obtain ⟨⟨a, b⟩, c⟩ := w
    show ν.mass a * ν.mass b * ν.mass c = _
    rw [← h]
    simp only [Prod.mk.injEq, and_assoc]) X

/-- Entropies of functions of two independent copies are computed on the product. -/
private theorem ent_pair_copies {α : Type} (P : Law Ω) (ν : Law G) (A B : Ω → G)
    (h : ∀ a b, (∑ ω, if A ω = a ∧ B ω = b then P.mass ω else 0) = ν.mass a * ν.mass b)
    (X : G × G → α) :
    ent P (fun ω => X (A ω, B ω)) = ent (ν.prod ν) X :=
  ent_map P _ (fun ω => (A ω, B ω)) (fun w => by
    obtain ⟨a, b⟩ := w
    show ν.mass a * ν.mass b = _
    rw [← h]
    simp only [Prod.mk.injEq]) X

end Dilate

/-- **Dilate.** The recovery step `dilate_recover`, the addition step `dilate_add` and the
dilate bound `dilate` of `ADNoise`, transferred from product laws to independent copies. -/
theorem dilate_verified : dilate := by
  refine ⟨fun Ω G _ _ _ P ν A B C h => ?_, fun Ω G _ _ _ P ν A B h => ?_⟩
  · intro H Δ
    have a1 : ent P (fun ω => A ω - 2 • B ω) =
        ent ((ν.prod ν).prod ν) (fun ω => ω.1.1 - 2 • ω.1.2) :=
      ent_triple_copies P ν A B C h (fun ω => ω.1.1 - 2 • ω.1.2)
    have a2 : ent P C = ent ((ν.prod ν).prod ν) (fun ω => ω.2) :=
      ent_triple_copies P ν A B C h (fun ω => ω.2)
    have a3 : ent P (fun ω => A ω - B ω - C ω) =
        ent ((ν.prod ν).prod ν) (fun ω => ω.1.1 - ω.1.2 - ω.2) :=
      ent_triple_copies P ν A B C h (fun ω => ω.1.1 - ω.1.2 - ω.2)
    have a4 : ent P (fun ω => C ω - B ω) = ent ((ν.prod ν).prod ν) (fun ω => ω.2 - ω.1.2) :=
      ent_triple_copies P ν A B C h (fun ω => ω.2 - ω.1.2)
    have hD := ent_sub_eq_differenceEntropy ν
    have hH := ent_id_eq_quotientEntropy ν
    have t1 : ent ((ν.prod ν).prod ν) (fun ω => ω.1.1 - ω.1.2) = differenceEntropy ν :=
      (ent_t12 ν ν ν (fun w => w.1 - w.2)).trans hD
    have t2 : ent ((ν.prod ν).prod ν) (fun ω => ω.1.1 - ω.2) = differenceEntropy ν :=
      (ent_t13 ν ν ν (fun w => w.1 - w.2)).trans hD
    have t3 : ent ((ν.prod ν).prod ν) (fun ω => ω.2 - ω.1.2) = differenceEntropy ν := by
      have h1 := ent_neg ((ν.prod ν).prod ν) (fun ω => ω.1.2 - ω.2)
      simp only [neg_sub] at h1
      rw [h1]
      exact (ent_t23 ν ν ν (fun w => w.1 - w.2)).trans hD
    have hr := dilate_recover ν
    have hs := dilate_add ν
    show ent P (fun ω => A ω - 2 • B ω) + ent P C ≤
        ent P (fun ω => A ω - B ω - C ω) + ent P (fun ω => C ω - B ω) ∧
      ent P (fun ω => A ω - B ω - C ω) + ent P (fun ω => C ω - B ω) ≤
        2 * quotientEntropy ν ⊥ + 3 * (differenceEntropy ν - quotientEntropy ν ⊥)
    rw [a1, a2, a3, a4]
    exact ⟨hr, by linarith⟩
  · have a1 : ent P (fun ω => A ω - 2 • B ω) = ent (ν.prod ν) (fun w => w.1 - 2 • w.2) :=
      ent_pair_copies P ν A B h (fun w => w.1 - 2 • w.2)
    show ent P (fun ω => A ω - 2 • B ω) ≤ _
    rw [a1]
    exact ApproximateDuality.dilate ν

/-! ## The returned blocks -/

section Blocks

variable {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ}

/-- The normalization of the conditioned law is the return probability of the four blocks. -/
private theorem block_normalizer (p : Fin k → Law G) (a : ℕ) :
    (∑ w : BlockTuple G k a, if ∑ i, w i = 0 then
        ∏ i, ∑ x, (blockLaws p a i).mass x * (blockLaws p a i).mass (x - w i) else 0) =
      returnMass (fun i => differenceLaw (blockLaws p a i)) := by
  have ht := (blockReturn p a).total
  simp only [blockReturn, returnLaw_mass, ← Finset.sum_div, productMass_eq,
    differenceLaw_mass] at ht
  exact (div_eq_one_iff_eq (returnMass_difference_pos _).ne').mp ht

/-- The conditioned law of the statements is the return law `blockReturn`. -/
private theorem eq_blockReturn (p : Fin k → Law G) (a : ℕ) (P : Law (BlockTuple G k a))
    (hP : ∀ w, P.mass w = (if ∑ i, w i = 0 then
        ∏ i, ∑ x, (blockLaws p a i).mass x * (blockLaws p a i).mass (x - w i) else 0) /
      ∑ w : BlockTuple G k a, if ∑ i, w i = 0 then
        ∏ i, ∑ x, (blockLaws p a i).mass x * (blockLaws p a i).mass (x - w i) else 0) :
    P = blockReturn p a := by
  refine Tuple.law_ext fun w => ?_
  rw [hP, block_normalizer, blockReturn, returnLaw_mass, productMass_eq]
  simp only [differenceLaw_mass]

/-- Under the return law the differences sum to zero, so `S = -(Y₁ + Y₂)` almost surely. -/
private theorem blockReturn_support (p : Fin k → Law G) (a : ℕ) (w : BlockTuple G k a)
    (hw : 0 < (blockReturn p a).mass w) :
    ∑ i, headPart w i = -(blockY₁ w + blockY₂ w) := by
  have hs : ∑ i, w i = 0 := by
    by_contra hne
    rw [blockReturn, returnLaw_mass, ite_eq_right hne, zero_div] at hw
    exact lt_irrefl _ hw
  rw [Fin.sum_univ_add, Fin.sum_univ_add] at hs
  rw [eq_neg_iff_add_eq_zero, ← hs]
  simp only [blockY₁, blockY₂, headPart, tailPart]

/-- The return probability is `2^{-d}` with `d = d_{4a}`. -/
private theorem block_event (p : Fin k → Law G) (a : ℕ) :
    returnMass (fun i => differenceLaw (blockLaws p a i)) =
      (2 : ℝ) ^ (-repeatedCollision p (4 * a)) := by
  rw [returnMass_blockLaws, repeatedCollision, neg_neg,
    rpow_bits (sum_sq_repeatedMass_pos p (4 * a))]

/-- The sum `Y₁ + Y₂` has entropy at most `d` (`block_ent`). -/
private theorem block_sum_ent (p : Fin k → Law G) (a : ℕ) :
    ent (blockReturn p a) (fun w => blockY₁ w + blockY₂ w) ≤ repeatedCollision p (4 * a) := by
  simpa using block_ent p a (fun _ => False) True True

/-- The block sum `Y₁` has entropy at most `d` (`block_ent`). -/
private theorem block_Y₁_ent (p : Fin k → Law G) (a : ℕ) :
    ent (blockReturn p a) blockY₁ ≤ repeatedCollision p (4 * a) := by
  simpa using block_ent p a (fun _ => False) True False

/-- The block sum `Y₂` has entropy at most `d` (`block_ent`). -/
private theorem block_Y₂_ent (p : Fin k → Law G) (a : ℕ) :
    ent (blockReturn p a) blockY₂ ≤ repeatedCollision p (4 * a) := by
  simpa using block_ent p a (fun _ => False) False True

/-- The sum `S` of the first block has entropy at most `d` (`block_ent`). -/
private theorem block_S_ent (p : Fin k → Law G) (a : ℕ) :
    ent (blockReturn p a) (fun w => ∑ i, headPart w i) ≤ repeatedCollision p (4 * a) := by
  simpa using block_ent p a (fun _ => True) False False

/-- Atoms of `(Y₁, Y₂)` are at most `2^{d - 3 d_a}` (`pushMass_blockReturn_pair_le_rpow`). -/
private theorem block_pair_le (p : Fin k → Law G) (a : ℕ) (y₁ y₂ : G) :
    (∑ w, if blockY₁ w = y₁ ∧ blockY₂ w = y₂ then (blockReturn p a).mass w else 0) ≤
      (2 : ℝ) ^ (-bits (∑ z, repeatedMass p (4 * a) z ^ 2) -
        3 * -bits (∑ z, repeatedMass p a z ^ 2)) := by
  rw [← pushMass_eq_sum (blockReturn p a) (fun w => (blockY₁ w, blockY₂ w)) (y₁, y₂) _
    fun w => Prod.mk_inj]
  exact pushMass_blockReturn_pair_le_rpow p a (y₁, y₂)

/-- The atom bound in the form of `blocks_noise`. -/
private theorem block_atom (p : Fin k → Law G) (a : ℕ) (w : BlockTuple G k a) :
    atom (blockReturn p a) (fun w => (blockY₁ w, blockY₂ w)) w ≤
      (2 : ℝ) ^ (repeatedCollision p (4 * a) - 3 * repeatedCollision p a) := by
  have h := pushMass_blockReturn_pair_le_rpow p a (blockY₁ w, blockY₂ w)
  rw [← classMass_comp] at h
  exact h

/-- Given the sum `S` of the first block, the first block `Z` and the pair `(Y₁, Y₂)` are
conditionally independent (`condIndep_of_factor`, `pushMass_blockReturn_joint`). -/
private theorem block_cond_indep (p : Fin k → Law G) (a : ℕ) (z : Fin (2 * a * k) → G)
    (y₁ y₂ s : G) :
    (∑ w, if headPart w = z ∧ blockY₁ w = y₁ ∧ blockY₂ w = y₂ ∧ ∑ i, headPart w i = s
        then (blockReturn p a).mass w else 0) *
        (∑ w, if ∑ i, headPart w i = s then (blockReturn p a).mass w else 0) =
      (∑ w, if headPart w = z ∧ ∑ i, headPart w i = s then (blockReturn p a).mass w else 0) *
        (∑ w, if blockY₁ w = y₁ ∧ blockY₂ w = y₂ ∧ ∑ i, headPart w i = s
          then (blockReturn p a).mass w else 0) := by
  have h := condIndep_of_factor (blockReturn p a) headPart (fun w => (blockY₁ w, blockY₂ w))
    (fun z => ∑ i, z i) (fun y => -(y.1 + y.2))
    (fun zs => (∏ i, (differenceLaw (cycleLaws p (2 * a) i)).mass (zs i)) /
      (∑ z, repeatedMass p (4 * a) z ^ 2))
    (fun y => sumMass (fun i => differenceLaw (cycleLaws p a i)) y.1 *
      sumMass (fun i => differenceLaw (cycleLaws p a i)) y.2)
    (pushMass_blockReturn_joint p a) z (y₁, y₂) s
  rw [pushMass_eq_sum _ (fun w => (headPart w, (blockY₁ w, blockY₂ w), ∑ i, headPart w i))
      (z, (y₁, y₂), s)
      (fun w => headPart w = z ∧ blockY₁ w = y₁ ∧ blockY₂ w = y₂ ∧ ∑ i, headPart w i = s)
      fun w => by simp only [Prod.mk_inj, and_assoc],
    pushMass_eq_sum _ (fun w => ∑ i, headPart w i) s (fun w => ∑ i, headPart w i = s)
      fun w => Iff.rfl,
    pushMass_eq_sum _ (fun w => (headPart w, ∑ i, headPart w i)) (z, s)
      (fun w => headPart w = z ∧ ∑ i, headPart w i = s) fun w => Prod.mk_inj,
    pushMass_eq_sum _ (fun w => ((blockY₁ w, blockY₂ w), ∑ i, headPart w i)) ((y₁, y₂), s)
      (fun w => blockY₁ w = y₁ ∧ blockY₂ w = y₂ ∧ ∑ i, headPart w i = s)
      fun w => by simp only [Prod.mk_inj, and_assoc]] at h
  exact h

/-- Conditional entropy given `S` through the chain rule for `S'`, when `S = -S'` almost
surely: `H(X, S) - H(S) = ∑ₜ P(S' = t) H(X | S' = t)`. -/
private theorem condEnt_eq {Ω α : Type} [Fintype Ω] (P : Law Ω) (X : Ω → α) (S S' : Ω → G)
    (hS : ∀ ω, 0 < P.mass ω → S ω = -S' ω) :
    recordEntropy P (fun ω ω' => X ω = X ω' ∧ S ω = S ω') -
        recordEntropy P (fun ω ω' => S ω = S ω') =
      ∑ t, pmass P.mass S' t * ent (condLaw P S' t) X := by
  have h1 : recordEntropy P (fun ω ω' => X ω = X ω' ∧ S ω = S ω') =
      ent P (fun ω => (X ω, S' ω)) := by
    rw [recordEntropy_and]
    refine ent_congr_supp _ _ _ fun ω ω' hω hω' => ?_
    simp only [Prod.mk.injEq]
    rw [hS ω hω, hS ω' hω', neg_inj]
  have h2 : recordEntropy P (fun ω ω' => S ω = S ω') = ent P S' :=
    ent_congr_supp _ _ _ fun ω ω' hω hω' => by rw [hS ω hω, hS ω' hω', neg_inj]
  rw [h1, h2, ent_chain]
  ring

/-- The mean conditional doubling given `S`, for any conditional laws `ν s` of `U` given
`S = s`, is `condDelta` for `S'` when `S = -S'` almost surely. -/
private theorem condDelta_eq {Ω : Type} [Fintype Ω] (P : Law Ω) (U S S' : Ω → G)
    (hS : ∀ ω, 0 < P.mass ω → S ω = -S' ω) (ν : G → Law G)
    (hν : ∀ s y, (ν s).mass y * (∑ ω, if S ω = s then P.mass ω else 0) =
      ∑ ω, if U ω = y ∧ S ω = s then P.mass ω else 0) :
    ∑ s, (∑ ω, if S ω = s then P.mass ω else 0) *
        (differenceEntropy (ν s) - quotientEntropy (ν s) ⊥) = condDelta P U S' := by
  rw [← Fintype.sum_equiv (Equiv.neg G) _ _ fun t => rfl]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hw : (∑ ω, if S ω = -t then P.mass ω else 0) = pmass P.mass S' t :=
    sum_ite_congr_supp P (fun ω => S ω = -t) (fun ω => S' ω = t) fun ω hω => by
      rw [hS ω hω, neg_inj]
  simp only [Equiv.neg_apply]
  rw [hw]
  rcases (pmass_nonneg P S' t).lt_or_eq with ht | ht
  · have hl : ν (-t) = (condLaw P S' t).map U := Tuple.law_ext fun y => by
      apply mul_right_cancel₀ ht.ne'
      calc (ν (-t)).mass y * pmass P.mass S' t
          = ∑ ω, if U ω = y ∧ S ω = -t then P.mass ω else 0 := by rw [← hw, hν]
        _ = ∑ ω, if U ω = y ∧ S' ω = t then P.mass ω else 0 :=
          sum_ite_congr_supp P (fun ω => U ω = y ∧ S ω = -t) (fun ω => U ω = y ∧ S' ω = t)
            fun ω hω => by rw [hS ω hω, neg_inj]
        _ = ((condLaw P S' t).map U).mass y * pmass P.mass S' t :=
          (pmass_condLaw_mul P U S' y t).symm
    rw [hl]
  · rw [← ht, zero_mul, zero_mul]

/-- The bound `Δ(Y₁ | Y₁ + Y₂) ≤ 6 I(Y₁; Y₂) + 4 H(Y₁ + Y₂) - 2 H(Y₁) - 2 H(Y₂)`, by `bsg`
applied to `Y₁, -Y₂`. -/
private theorem block_bsg {Ω : Type} [Fintype Ω] (P : Law Ω) (Y₁ Y₂ : Ω → G) :
    condDelta P Y₁ (fun ω => Y₁ ω + Y₂ ω) ≤
      6 * (ent P Y₁ + ent P Y₂ - ent P (fun ω => (Y₁ ω, Y₂ ω))) +
        4 * ent P (fun ω => Y₁ ω + Y₂ ω) - 2 * ent P Y₁ - 2 * ent P Y₂ := by
  have h := bsg P Y₁ (fun ω => -Y₂ ω)
  have f : (fun ω => Y₁ ω - -Y₂ ω) = fun ω => Y₁ ω + Y₂ ω := funext fun ω => sub_neg_eq_add _ _
  have j : ent P (fun ω => (Y₁ ω, -Y₂ ω)) = ent P (fun ω => (Y₁ ω, Y₂ ω)) :=
    ent_congr _ _ _ fun ω ω' => by simp only [Prod.mk.injEq, neg_inj]
  rw [f, j, ent_neg] at h
  exact h

end Blocks

/-- **Blocks.** On the return law (`eq_blockReturn`): the return probability, `S = -(Y₁ + Y₂)`,
conditional independence (`condIndep_of_factor`), the atom bound
(`pushMass_blockReturn_pair_le_rpow`), the entropy bounds and `Δ(Y₁ | S) ≤ 18 e`
(`blocks_noise`, `bsg`). -/
theorem blocks_verified : blocks := by
  intro G _ _ k a p L D E d da e P hP Z Y₁ Y₂ S H H₁₂ H₁S I
  obtain rfl : P = blockReturn p a := eq_blockReturn p a P hP
  have hsupp : ∀ w, 0 < (blockReturn p a).mass w → S w = -(Y₁ w + Y₂ w) :=
    fun w hw => blockReturn_support p a w hw
  obtain ⟨hj, hΔ⟩ := blocks_noise (blockReturn p a) blockY₁ blockY₂ d da (block_sum_ent p a)
    (block_Y₁_ent p a) (block_Y₂_ent p a) (fun w _ => block_atom p a w)
  have hj' : 2 * d - 3 * e ≤ ent (blockReturn p a) (fun w => (Y₁ w, Y₂ w)) := hj
  have h₁ : H Y₁ ≤ d := block_Y₁_ent p a
  have h₂ : H Y₂ ≤ d := block_Y₂_ent p a
  have hS : H S ≤ d := block_S_ent p a
  have he : e = d - da := rfl
  have e12 : H₁₂ = ent (blockReturn p a) (fun w => (Y₁ w, Y₂ w)) := recordEntropy_and _ Y₁ Y₂
  have e1S : H₁S = ent (blockReturn p a) (fun w => (Y₁ w, Y₂ w)) := by
    show recordEntropy (blockReturn p a) (fun w w' => Y₁ w = Y₁ w' ∧ S w = S w') = _
    rw [recordEntropy_and _ Y₁ S]
    refine ent_congr_supp _ _ _ fun ω ω' hω hω' => ?_
    simp only [Prod.mk.injEq]
    rw [hsupp ω hω, hsupp ω' hω', neg_inj]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, add_left_cancel (h2.trans (by rw [h1]))⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h1, h2]⟩
  have hpair : ent (blockReturn p a) (fun w => (Y₁ w, Y₂ w)) ≤ H Y₁ + H Y₂ :=
    ent_pair_le _ Y₁ Y₂
  have hI : I = H Y₁ + H Y₂ - H₁₂ := rfl
  have eSS : ent (blockReturn p a) (fun w => Y₁ w + Y₂ w) = H S :=
    (ent_congr_supp _ _ _ fun ω ω' hω hω' => by rw [hsupp ω hω, hsupp ω' hω', neg_inj]).symm
  have hb : condDelta (blockReturn p a) Y₁ (fun w => Y₁ w + Y₂ w) ≤
      6 * (H Y₁ + H Y₂ - ent (blockReturn p a) (fun w => (Y₁ w, Y₂ w))) +
        4 * ent (blockReturn p a) (fun w => Y₁ w + Y₂ w) - 2 * H Y₁ - 2 * H Y₂ :=
    block_bsg _ Y₁ Y₂
  have hu : 6 * I + 4 * H S - 2 * H Y₁ - 2 * H Y₂ ≤ 18 * e := by linarith
  refine ⟨?_, fun w hw => ?_, fun z y₁ y₂ s => block_cond_indep p a z y₁ y₂ s,
    fun y₁ y₂ => block_pair_le p a y₁ y₂, by linarith, by linarith, by linarith, by linarith,
    by linarith, fun ν hν => ⟨?_, hu⟩⟩
  · exact (block_normalizer p a).trans (block_event p a)
  · rw [hsupp w hw, neg_neg]
  · rw [condDelta_eq _ Y₁ S (fun w => Y₁ w + Y₂ w) hsupp ν hν]
    linarith

/-! ## The digits -/

/-- **Digits.** Each form `T` on the first two blocks has
`H(T | S) ≤ H(T + Y₁ | S) ≤ d + 57 ⌈log q⌉ e`: pass from `S` to `-(Y₁ + Y₂)` (`condEnt_eq`)
and apply `digits` of `ADNoise` to the conditional laws of `Z` and `Y₁` given `Y₁ + Y₂`, which
are independent (`block_indep`), with the noise bounds of `blocks_noise`. -/
theorem digits_verified : digits := by
  intro G _ _ k a p L D E d e P hP Z Y₁ S HS q c T
  obtain rfl : P = blockReturn p a := eq_blockReturn p a P hP
  have hsupp : ∀ w, 0 < (blockReturn p a).mass w → S w = -(Y₁ w + blockY₂ w) :=
    fun w hw => blockReturn_support p a w hw
  have h1 : HS T = ∑ t, pmass (blockReturn p a).mass (fun w => blockY₁ w + blockY₂ w) t *
      ent (condLaw (blockReturn p a) (fun w => blockY₁ w + blockY₂ w) t) T :=
    condEnt_eq _ T S _ hsupp
  have h2 : HS (fun w => T w + Y₁ w) =
      ∑ t, pmass (blockReturn p a).mass (fun w => blockY₁ w + blockY₂ w) t *
        ent (condLaw (blockReturn p a) (fun w => blockY₁ w + blockY₂ w) t)
          (fun w => T w + Y₁ w) :=
    condEnt_eq _ _ S _ hsupp
  rw [h1, h2]
  have hS : ent (blockReturn p a) (fun w => blockY₁ w + blockY₂ w) ≤ d := block_sum_ent p a
  obtain ⟨hjoint, hdelta⟩ := blocks_noise (blockReturn p a) blockY₁ blockY₂ d
    (repeatedCollision p a) hS (block_Y₁_ent p a) (block_Y₂_ent p a)
    (fun w _ => block_atom p a w)
  have hj : ent (blockReturn p a) (fun x => (blockY₁ x, blockY₂ x)) =
      ent (blockReturn p a) (fun x => (blockY₁ x, blockY₁ x + blockY₂ x)) :=
    ent_congr _ _ _ fun x x' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1, h2]⟩
      · rintro ⟨h1, h2⟩; rw [h1] at h2; exact ⟨h1, add_left_cancel h2⟩
  have hind : ∀ t, 0 < pmass (blockReturn p a).mass (fun w => blockY₁ w + blockY₂ w) t →
      ∀ z y, pmass (condLaw (blockReturn p a) (fun w => blockY₁ w + blockY₂ w) t).mass
          (fun i => (headPart i, blockY₁ i)) (z, y) =
        pmass (condLaw (blockReturn p a) (fun w => blockY₁ w + blockY₂ w) t).mass headPart z *
          pmass (condLaw (blockReturn p a) (fun w => blockY₁ w + blockY₂ w) t).mass blockY₁ y :=
    fun t ht => block_indep p a t ht
  -- the laws on `Fin (2ak) → G` in `digits` use classical equality of indices
  let _ : DecidableEq (Fin (2 * a * k)) := fun i j => Classical.propDecidable (i = j)
  have h := ApproximateDuality.digits
    (fun t => pmass (blockReturn p a).mass (fun w => blockY₁ w + blockY₂ w) t)
    (pmass_nonneg (blockReturn p a) (fun w => blockY₁ w + blockY₂ w))
    (fun t => (condLaw (blockReturn p a) (fun w => blockY₁ w + blockY₂ w) t).map headPart)
    (fun t => (condLaw (blockReturn p a) (fun w => blockY₁ w + blockY₂ w) t).map blockY₁) d e
    (fun r hr => condNoisyEnt_condLaw_le (blockReturn p a) headPart blockY₁ _ d hind r
      (block_subsets p a r hr))
    (cond_noise_lower (blockReturn p a) blockY₁ _ d e hS (hjoint.trans_eq hj)) hdelta
    (Nat.clog 2 q) (fun i => (c i).val)
    (fun i => lt_of_lt_of_le (c i).isLt (Nat.le_pow_clog one_lt_two q))
  have e1 : ∑ t, pmass (blockReturn p a).mass (fun w => blockY₁ w + blockY₂ w) t *
      ent ((condLaw (blockReturn p a) (fun w => blockY₁ w + blockY₂ w) t).map headPart)
        (form fun i => (c i).val) =
      ∑ t, pmass (blockReturn p a).mass (fun w => blockY₁ w + blockY₂ w) t *
        ent (condLaw (blockReturn p a) (fun w => blockY₁ w + blockY₂ w) t) T :=
    Finset.sum_congr rfl fun t _ =>
      congrArg (pmass (blockReturn p a).mass (fun w => blockY₁ w + blockY₂ w) t * ·)
        (ent_map (condLaw (blockReturn p a) (fun w => blockY₁ w + blockY₂ w) t) _ headPart
          (fun _ => rfl) (form fun i => (c i).val)).symm
  have e2 : condNoisyEnt (fun t => pmass (blockReturn p a).mass (fun w => blockY₁ w + blockY₂ w) t)
      (fun t => (condLaw (blockReturn p a) (fun w => blockY₁ w + blockY₂ w) t).map headPart)
      (fun t => (condLaw (blockReturn p a) (fun w => blockY₁ w + blockY₂ w) t).map blockY₁)
      (fun i => (c i).val) =
      ∑ t, pmass (blockReturn p a).mass (fun w => blockY₁ w + blockY₂ w) t *
        ent (condLaw (blockReturn p a) (fun w => blockY₁ w + blockY₂ w) t)
          (fun w => T w + Y₁ w) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases (pmass_nonneg (blockReturn p a) (fun w => blockY₁ w + blockY₂ w) t).lt_or_eq with
      ht | ht
    · exact congrArg (pmass (blockReturn p a).mass (fun w => blockY₁ w + blockY₂ w) t * ·)
        (noisyEnt_condLaw (blockReturn p a) headPart blockY₁ _ t (hind t ht) _)
    · simp only [← ht, zero_mul]
  exact ⟨e1.symm.trans_le (h.1.trans_eq e2), e2.symm.trans_le h.2⟩

/-- A Bernoulli quarter-bit gives a return law with a nonzero determinant. -/
theorem dependent_verified : dependent := by
  refine ⟨Dependent.quarterBit, ?_, Dependent.return_last_two_dependent⟩
  norm_num [Dependent.quarterBit]

end ApproximateDuality.Noise
