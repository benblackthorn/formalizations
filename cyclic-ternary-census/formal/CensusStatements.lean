module

public import CatalogueWords
public import CensusDefinitions

public section

namespace Census

/-- The inert-prime criterion at a single frequency. -/
@[expose] def InertCriterion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 3 = 2 → ∀ (a : Word 47) (z : Eisenstein p),
    z ^ 47 = 1 → z * star z = 1 → (∑ j : ZMod 47, z ^ j.val) = 0 →
    ZMod.castHom (dvd_mul_right p p) (ZMod p) (residual p a z) = 0 →
    residual p a z ≠ 0 → ¬ ∃ b, Pair a b

/-- The exact list has 1,125 distinct ternary words, each without a mate. -/
@[expose] def InertCatalogue : Prop :=
  inertWords.length = 1125 ∧ (inertWords.map (digits (n := 47))).Nodup ∧
    ∀ w ∈ inertWords, ¬ ∃ b, Pair (digits (n := 47) w) b

/-- All orientations of the first supplied parent in width-five class 150. -/
@[expose] def FibreFifty : Prop :=
  ∀ u v : Word 50, sameColumns u (digits 690939933050246226401647) 25 →
    sameColumns v (digits 716899244775452140297367) 25 → ¬ Pair u v

/-- All orientations of the two printed words with the prescribed proper quotients. -/
@[expose] def FibreFiftySix : Prop :=
  ∀ u v : Word 56, sameColumns u (digits 341593602024513711311556803) 28 →
    sameColumns v (digits 381176908778380991165688161) 28 → ¬ Pair u v

/-- Divisors of twelve are exactly the working moduli for each of the forty supplied pairs. -/
@[expose] def FiftyResidues : Prop :=
  residuePairs.length = 40 ∧ residuePairs.Nodup ∧
    ∀ q ∈ residuePairs, ¬ Pair (digits (n := 50) q.1) (digits q.2) ∧
      ∀ m : ℕ, congruentLags m (digits (n := 50) q.1) (digits q.2) ↔ m ∣ 12

/-- The two coefficients of a ternary permutation correlation modulo three. -/
@[expose] def PermutationCongruence : Prop :=
  ∀ (ι : Type) [Fintype ι] (w : ι → ZMod 3) (σ : Equiv.Perm ι),
    let p := ∑ j, integralLetter (w j) * star (integralLetter (w (σ j)))
    (p.re : ZMod 3) = (Fintype.card ι : ZMod 3) ∧ (p.im : ZMod 3) = 0

/-- A single small-field character, with all its primitive powers, detects the supplied words. -/
@[expose] def QuotientCharacters : Prop :=
  (∀ q ∈ residuePairs, ∀ u ∈ ([1, 3, 7, 9] : List ℕ),
    fieldPower (digits (n := 50) q.1) (tenRoot ^ u) +
      fieldPower (digits (n := 50) q.2) (tenRoot ^ u) ≠ 102) ∧
  (∀ q ∈ realResidues, ∀ u ∈ ([1, 3, 5, 7] : List ℕ),
    fieldPower (digits (n := 56) q.1) (eightRoot ^ u) +
      fieldPower (digits (n := 56) q.2) (eightRoot ^ u) ≠ 114) ∧
  (∀ a b : Word 50, Pair a b → fieldPower a tenRoot + fieldPower b tenRoot = 102) ∧
    ∀ a b : Word 56, Pair a b → fieldPower a eightRoot + fieldPower b eightRoot = 114

/-- At 50 the lower native modulus and every proper quotient really are compatible. -/
@[expose] def FiftyParityWitness : Prop :=
  let a := digits (n := 50) parityWitness.1
  let b := digits (n := 50) parityWitness.2
  (∀ w ∈ [a, b], inventory w 0 = 16 ∧ inventory w 1 = 17 ∧ inventory w 2 = 17) ∧
  (∀ d : Fin 50, d.val ≠ 0 → d.val ∣ 50 → exactQuotient a b d.val) ∧
    congruentLags 2 a b ∧ ¬congruentLags 4 a b

/-- Exact lag tests on the specified modulo-four survivors. -/
@[expose] def QuotientLagObstructions : Prop :=
    (∀ q ∈ residuePairs, ∃ r ∈ ([0, 1, 2] : List (Fin 10)),
      quotientError (digits (n := 50) q.1) (digits q.2) 10 r.val ≠ 0) ∧
    (∀ x y : Fin 10, ∃ q ∈ residuePairs,
      quotientError (digits (n := 50) q.1) (digits q.2) 10 x.val = 0 ∧
      quotientError (digits (n := 50) q.1) (digits q.2) 10 y.val = 0) ∧
    (∀ q ∈ realResidues, ∀ r : Fin 8,
      quotientError (digits (n := 56) q.1) (digits q.2) 8 r.val =
        (if r = 0 then -48 else if r = 4 then 48 else 0 : IntegralEisenstein)) ∧
    (∀ a b : Word 56, Pair a b → eightEnergy a b = 100) ∧
      ∀ q ∈ realResidues, eightEnergy (digits (n := 56) q.1) (digits q.2) = 52

/-- The independent residues at twice a known exact width. -/
@[expose] def DoubleWidthReduction : Prop :=
  ∀ (n h : ℕ) [NeZero n] (a b : Word n), 0 < h → 2*h ∣ n → exactQuotient a b h →
    (exactQuotient a b (2*h) ↔ ∀ r ≤ h/2, quotientError a b (2*h) r = 0)

/-- All individual words occurring in the two lists of modulo-four survivors lack a mate. -/
@[expose] def EvenSingleExclusions : Prop :=
  let words50 := (residuePairs.flatMap (fun q => [q.1, q.2])).eraseDups
  let words56 := (realResidues.flatMap (fun q => [q.1, q.2])).eraseDups
  words50.length = 79 ∧ words56.length = 8 ∧
    (∀ w ∈ words50, ¬ ∃ b : Word 50, Pair (digits w) b) ∧
    (∀ w ∈ words56, ¬ ∃ b : Word 56, Pair (digits w) b)

end Census
