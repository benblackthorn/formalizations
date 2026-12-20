module

public import FactorRigidity
public import ScalarTimeStatement
public import FrameFifty
import CensusInert
import NativeCorrelation
import ScalarTimeNorm

/-! FactorRigidity proves the uniform-residue theorem. Here we prove the remaining
seven statements of Challenge and give examples for all eight. -/

public section

namespace Census.IntegralMates

open Census.TimeNorm (conv cj corr reduced residualSeries scalarRow MatchesProfile)

-- Match the ring operations in Challenge even when imported proofs supply a field instance.
attribute [-instance] ZMod.instField

/-- At a length n ≡ 2 (mod 3), an integral complement whose residues are invariant under the
reflection j ↦ c − j is a mate up to a common sign. -/
theorem reflectedResidues {n : ℕ} [NeZero n] (hn : (n : ZMod 3) = -1) (a : Word n)
    (x : ZMod n → IntegralEisenstein) (h : TernaryFactor.Factor a x) (c : ZMod n)
    (r : ∀ j, TernaryFactor.residue (x (c-j)) = TernaryFactor.residue (x j)) :
    TernaryFactor.Physical a x := by
  exact Census.TernaryFactor.factorReconstruction.2.1 n hn a x h c r

/-- At a length n ≡ 2 (mod 3) with 3^d ≡ −1 (mod n) for some d > 0, every integral complement
is a mate up to a common sign. -/
theorem reversingPower {n : ℕ} [NeZero n] (hn : (n : ZMod 3) = -1) (d : ℕ)
    (hd : 0 < d) (hr : (3 : ZMod n)^d = -1) (a : Word n) (x : ZMod n → IntegralEisenstein)
    (h : TernaryFactor.Factor a x) : TernaryFactor.Physical a x := by
  exact Census.TernaryFactor.factorReconstruction.2.2.1 n d hn hd hr a x h

/-- A word of length 50 has a mate exactly when it has an integral complement. -/
theorem lengthFifty (a : Word 50) : (∃ b, Pair a b) ↔ ∃ x, TernaryFactor.Factor a x := by
  exact Census.TernaryFactor.factorReconstruction.2.2.2 a

/-- Let p ≡ 2 (mod 3) be prime, and let `z` in ℤ[ω] modulo p² satisfy `z ^ 47 = 1`,
`z * star z = 1` and `∑ j, z ^ j = 0`. If the residual of a length-47 word at `z` is divisible
by p and nonzero modulo p², the word has no mate. -/
theorem inertPrimeAtFortySeven (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) (a : Word 47)
    (z : Eisenstein p) (ht : z^47 = 1) (hu : z * star z = 1) (hs : (∑ j : ZMod 47, z^j.val) = 0)
    (hz : ZMod.castHom (dvd_mul_right p p) (ZMod p) (residual p a z) = 0)
    (hn : residual p a z ≠ 0) : ¬ ∃ b, Pair a b := by
  exact Census.inertCriterion p hp a z ht hu hs hz hn

/-- The integer row gives every coefficient of the centered convolution. -/
theorem scalarIntegrality :
  ∀ (n : ℕ) [NeZero n] (m : ℤ), (n : ℤ) = 3*m-1 →
  ∀ b : Word n, (∑ j, integralLetter (b j)) = -1 →
  ∀ i : ZMod n, (scalarRow m b i : IntegralEisenstein) =
    conv (reduced b) (cj (reduced b)) i - (m : IntegralEisenstein) := by
  exact Census.TimeNorm.scalarIntegrality

/-- Each coefficient of the centered correlation equals the residual from the other word. -/
theorem scalarComplement :
  ∀ (n : ℕ) [NeZero n] (m : ℤ), (n : ℤ) = 3*m-1 →
  ∀ a b : Word n, (∑ j, integralLetter (a j)) = -1 →
    (∑ j, integralLetter (b j)) = -1 → Pair a b →
  ∀ i : ZMod n, corr (reduced b) i - 2*(m : IntegralEisenstein) = residualSeries m a i := by
  exact Census.TimeNorm.scalarComplement

/-- Scalar norm identities for a word by itself and for a word in a native pair. -/
theorem scalarTimeNorm :
  ∀ (n : ℕ) [NeZero n] (m : ℤ), (n : ℤ) = 3*m-1 →
  (∀ b : Word n, (∑ j, integralLetter (b j)) = -1 →
    MatchesProfile m b (fun i => corr (reduced b) i - 2*(m:IntegralEisenstein))) ∧
  ∀ (a b : Word n), (∑ j, integralLetter (a j)) = -1 →
    (∑ j, integralLetter (b j)) = -1 → Pair a b → MatchesProfile m b (residualSeries m a) := by
  exact Census.TimeNorm.scalarTimeNorm

namespace Examples

/-- The length-five word with exponents 0, 1, 2, 2, 1: the base-three digits of 156, least
significant first. -/
@[expose] def fiveWord : Word 5 := Census.digits 156

/-- The integral coefficients of the length-five word. -/
@[expose] def fiveLetters (j : ZMod 5) : IntegralEisenstein :=
  integralLetter (fiveWord j)

private theorem fiveFactor : TernaryFactor.Factor fiveWord fiveLetters := by
  unfold TernaryFactor.Factor
  decide +kernel

private theorem negativeFiveFactor : TernaryFactor.Factor fiveWord (fun j => -fiveLetters j) := by
  unfold TernaryFactor.Factor
  decide +kernel

/-- A nonconstant length-five word has a complement with all residues one. -/
theorem uniformAtFive :
    fiveLetters 0 ≠ fiveLetters 1 ∧
      TernaryFactor.Factor fiveWord fiveLetters ∧
      (∀ j, TernaryFactor.residue (fiveLetters j) = 1) ∧
      (∃ b, Pair fiveWord b ∧ ∀ j, fiveLetters j = integralLetter (b j)) := by
  have residues : ∀ j, TernaryFactor.residue (fiveLetters j) = 1 := by decide +kernel
  exact ⟨by decide +kernel, fiveFactor, residues,
    uniformResidue fiveWord fiveLetters fiveFactor residues⟩

/-- The negative complement at length five has residues invariant under the reflection j ↦ 1 − j. -/
theorem reflectionAtFive :
    (5 : ZMod 3) = -1 ∧
      fiveLetters 0 ≠ fiveLetters 1 ∧ TernaryFactor.residue (-fiveLetters 0) = -1 ∧
      TernaryFactor.Factor fiveWord (fun j => -fiveLetters j) ∧
      (∀ j : ZMod 5, TernaryFactor.residue (-fiveLetters (1-j)) =
        TernaryFactor.residue (-fiveLetters j)) ∧
      TernaryFactor.Physical fiveWord (fun j => -fiveLetters j) := by
  have reflected : ∀ j : ZMod 5, TernaryFactor.residue (-fiveLetters (1-j)) =
      TernaryFactor.residue (-fiveLetters j) := by decide +kernel
  exact ⟨by decide, by decide +kernel, by decide +kernel, negativeFiveFactor, reflected,
    reflectedResidues (by decide) fiveWord (fun j => -fiveLetters j) negativeFiveFactor 1 reflected⟩

/-- The negative complement also meets the reversing-power hypotheses, since 3² ≡ −1 modulo 5. -/
theorem reversingAtFive :
    (5 : ZMod 3) = -1 ∧ 0 < (2 : ℕ) ∧ (3 : ZMod 5)^2 = -1 ∧
      fiveLetters 0 ≠ fiveLetters 1 ∧ TernaryFactor.Factor fiveWord (fun j => -fiveLetters j) ∧
      TernaryFactor.Physical fiveWord (fun j => -fiveLetters j) := by
  exact ⟨by decide, by decide, by decide, by decide +kernel, negativeFiveFactor,
    reversingPower (by decide) 2 (by decide) (by decide) fiveWord (fun j => -fiveLetters j)
      negativeFiveFactor⟩

open AntipodalParity in
/-- The length-50 equivalence applied to the nonconstant first row of the first supplied
width-25 parent in width-five class 150. -/
theorem antipodalWordAtFifty :
    FrameFifty.a 0 ≠ FrameFifty.a 2 ∧
      ((∃ b, Pair FrameFifty.a b) ↔ ∃ x, TernaryFactor.Factor FrameFifty.a x) := by
  exact ⟨by decide +kernel, lengthFifty FrameFifty.a⟩

/-- The length-47 word of the article's inert-prime example. -/
@[expose] def inertWord : Word 47 := Census.digits 16723122555220407511632

/-- The value 10300 + 1104ω modulo 281² of the character in the inert-prime example. -/
@[expose] def inertCharacter : Eisenstein 281 := ⟨10300, 1104⟩

/-- With p = 281, the example word has residual 51,704 = 184 · 281 modulo 281²: divisible by
281 and nonzero modulo 281². So it has no mate. -/
theorem inertAt281 :
    Nat.Prime 281 ∧ 281 % 3 = 2 ∧ inertWord 0 ≠ inertWord 3 ∧
      inertCharacter^47 = 1 ∧ inertCharacter * star inertCharacter = 1 ∧
      (∑ j : ZMod 47, inertCharacter^j.val) = 0 ∧
      residual 281 inertWord inertCharacter = 51704 ∧
      ZMod.castHom (dvd_mul_right 281 281) (ZMod 281) (residual 281 inertWord inertCharacter) = 0 ∧
      residual 281 inertWord inertCharacter ≠ 0 ∧ ¬ ∃ b, Pair inertWord b := by
  have prime : Nat.Prime 281 := by decide +kernel
  have period : inertCharacter^47 = 1 := by decide +kernel
  have unitNorm : inertCharacter * star inertCharacter = 1 := by decide +kernel
  have sumZero : (∑ j : ZMod 47, inertCharacter^j.val) = 0 := by decide +kernel
  have divides : ZMod.castHom (dvd_mul_right 281 281) (ZMod 281)
      (residual 281 inertWord inertCharacter) = 0 := by
    decide +kernel
  have nonzero : residual 281 inertWord inertCharacter ≠ 0 := by decide +kernel
  let _ : Fact (Nat.Prime 281) := ⟨prime⟩
  exact ⟨prime, by decide, by decide +kernel, period, unitNorm, sumZero, by decide +kernel,
    divides, nonzero, inertPrimeAtFortySeven 281 (by decide) inertWord inertCharacter
      period unitNorm sumZero divides nonzero⟩

/-- The two-letter word used for the scalar identities is a normalized self-pair. -/
theorem normalizedPairAtTwo :
    let b := Census.digits (n := 2) 7
    (∑ j, integralLetter (b j)) = -1 ∧ Pair b b := by
  let b := Census.digits (n := 2) 7
  exact ⟨by decide +kernel,
    (TernaryMate.native_iff b b).mp (by unfold TernaryMate.IsPair; decide +kernel)⟩

/-- The word with exponents 1 and 2 has sum −1 and pairs with itself.
At lag one both coefficient identities hold, and its scalar row sums to one. -/
theorem scalarAtTwo :
    let b := Census.digits (n := 2) 7
    Pair b b ∧
      (scalarRow 1 b 1 : IntegralEisenstein) =
        conv (reduced b) (cj (reduced b)) 1 - 1 ∧
      corr (reduced b) 1 - 2 = residualSeries 1 b 1 ∧
      (∑ j, scalarRow 1 b j) = 1 := by
  let b := Census.digits (n := 2) 7
  have hb := normalizedPairAtTwo.1
  have hp := normalizedPairAtTwo.2
  refine ⟨hp, ?_, ?_, ?_⟩
  · simpa using scalarIntegrality 2 1 (by decide) b hb 1
  · simpa using scalarComplement 2 1 (by decide) b b hb hb hp 1
  · exact ((scalarTimeNorm 2 1 (by decide)).1 b hb).1

end Examples

end Census.IntegralMates
