module

import CensusRoots
public import FactorRigidity
public import EvenSingleRows
public import SpectralBoundary
import ScalarTimeNorm
import TerminalCertificate
import QuotientLagTests
import QuotientLagSymmetry

open Census

namespace Census.Examples

/-- The inert-prime residual on the word displayed in the article. -/
theorem inertWord :
    ∃ a : Word 47, residual 281 a ⟨10300, 1104⟩ = 51704 ∧ ¬ ∃ b, Pair a b := by
  let a := digits (n := 47) 16723122555220407511632
  let z : Eisenstein 281 := ⟨10300, 1104⟩
  have : Fact (Nat.Prime 281) := ⟨TernaryMate.Primes.p281.property⟩
  refine ⟨a, by decide +kernel, ?_⟩
  exact inertCriterion 281 (by decide) a z (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The first entry in the inert-prime catalogue. -/
theorem firstInert :
    ∃ a : Word 47, a = digits 14319521537234916500172 ∧ ¬ ∃ b, Pair a b := by
  exact ⟨_, rfl, inertCatalogue.2.2 _ (by decide +kernel)⟩

/-- The first terminal pair at its natural clock has a forbidden pooled power. -/
theorem firstClock :
    terminalPower (digits 17277847419133709949164) +
      terminalPower (digits 16369478453167927901862) ≠ 96 := by
  have h := (terminalCharacter.2.2.2 (17277847419133709949164, 16369478453167927901862)
    (by decide +kernel) (1 : ZMod 47) (by decide)).1
  simpa only [one_mul] using h

/-- The literal length-50 frame is in its own excluded fibre. -/
theorem frame50 :
    ∃ a b : Word 50, sameColumns a (digits 690939933050246226401647) 25 ∧
      sameColumns b (digits 716899244775452140297367) 25 ∧ ¬ Pair a b := by
  let a := digits (n := 50) 690939933050246226401647
  let b := digits (n := 50) 716899244775452140297367
  have ha : sameColumns a a 25 := fun _ => Or.inl ⟨rfl, rfl⟩
  have hb : sameColumns b b 25 := fun _ => Or.inl ⟨rfl, rfl⟩
  exact ⟨a, b, ha, hb, fibreFifty a b ha hb⟩

/-- The printed length-56 pair belongs to the excluded antipodal fibre. -/
theorem frame56 :
    ∃ a b : Word 56, sameColumns a (digits 341593602024513711311556803) 28 ∧
      sameColumns b (digits 381176908778380991165688161) 28 ∧ ¬ Pair a b := by
  let a := digits (n := 56) 341593602024513711311556803
  let b := digits (n := 56) 381176908778380991165688161
  have ha : sameColumns a a 28 := fun _ => Or.inl ⟨rfl, rfl⟩
  have hb : sameColumns b b 28 := fun _ => Or.inl ⟨rfl, rfl⟩
  exact ⟨a, b, ha, hb, fibreFiftySix a b ha hb⟩

private def rotationSum : IntegralEisenstein :=
  let w : ZMod 5 → ZMod 3 := fun j => j.val
  ∑ j, integralLetter (w j) * star (integralLetter (w ((Equiv.addLeft 1) j)))

/-- A nonconstant word and a nonidentity rotation. -/
theorem fiveCycle : (rotationSum.re : ZMod 3) = 2 ∧ (rotationSum.im : ZMod 3) = 0 := by
  exact permutationCongruence (ZMod 5) (fun j => j.val) (Equiv.addLeft 1)

private def first50 : ℕ × ℕ := (331160710447900195426655, 129804776848276949104183)

/-- For this pair modulus six works and modulus eight fails. -/
theorem sixAndEight :
    congruentLags 6 (digits (n := 50) first50.1) (digits first50.2) ∧
      ¬congruentLags 8 (digits (n := 50) first50.1) (digits first50.2) := by
  have h := (fiftyResidues.2.2 first50 (by decide +kernel)).2
  exact ⟨(h 6).mpr (by decide), fun h₈ => (by decide : ¬8 ∣ 12) ((h 8).mp h₈)⟩

/-- An explicit failure at the primitive order-ten character. -/
theorem firstWidthTen :
    fieldPower (digits (n := 50) first50.1) tenRoot +
      fieldPower (digits (n := 50) first50.2) tenRoot ≠ 102 := by
  simpa only [pow_one] using
    quotientCharacters.1 first50 (by decide +kernel) 1 (by decide)

/-- The modulus-two example is a concrete pair of words. -/
theorem parityBoundary :
    congruentLags 2 (digits (n := 50) parityWitness.1) (digits parityWitness.2) ∧
      ¬congruentLags 4 (digits (n := 50) parityWitness.1) (digits parityWitness.2) :=
  fiftyParityWitness.2.2

/-- The first real-sector orientation has insufficient energy. -/
theorem firstWidthEight :
    eightEnergy (digits (n := 56) 244861900135126725846722243)
      (digits 380163062442104343178462247) = 52 :=
  quotientLagObstructions.2.2.2.2
    (244861900135126725846722243, 380163062442104343178462247) (by decide +kernel)

/-- These words pass the width-five fold and the first two independent width-ten lags. -/
theorem fiveToTen :
    ∃ a b : Word 50, exactQuotient a b 5 ∧
      quotientError a b 10 0 = 0 ∧ quotientError a b 10 1 = 0 ∧ ¬exactQuotient a b 10 := by
  let a := digits (n := 50) 21084352798275577601255
  let b := digits (n := 50) 570600195948422560177755
  have h₅ : exactQuotient a b 5 := by
    unfold exactQuotient
    decide +kernel
  refine ⟨a, b, h₅, by decide +kernel, by decide +kernel, ?_⟩
  intro all
  have hr := ((doubleWidthReduction 50 5 a b (by decide) (by decide) h₅).mp all) 2 (by decide)
  exact (by decide +kernel : quotientError a b 10 2 ≠ 0) hr

/-- The scalar time row of the supplied positive control has squared length 270. -/
theorem scalarBoundary :
    let b := digits (n := 47) 25113393879526202224014
    (∑ j, TimeNorm.scalarRow 16 b j ^ 2) = 270 := by decide +kernel

/-- The zero-lag identity recovers the energy of the explicit positive control. -/
theorem scalarBoundaryTransfer :
    let b := digits (n := 47) 25113393879526202224014
    let h := fun i => TimeNorm.corr (TimeNorm.reduced b) i - 32
    TimeNorm.conv h (TimeNorm.rev h) 0 - 11520 = (270 : IntegralEisenstein) := by
  let b := digits (n := 47) 25113393879526202224014
  have hb : ∑ j, integralLetter (b j) = -1 := by decide +kernel
  have eq := (((TimeNorm.scalarTimeNorm 47 16 (by decide)).1 b hb).2 0).symm
  have good : ∑ j, TimeNorm.scalarRow 16 b j ^ 2 = 270 := scalarBoundary
  norm_num at eq ⊢
  refine eq.trans ?_
  simp only [← sq]
  exact_mod_cast good

/-- The real-sector word with this base-three expansion cannot appear in any length-56 pair. -/
theorem realWord : ¬ ∃ b : Word 56, Pair (digits 191816122364604119013213443) b :=
  evenSingleExclusions.2.2.2 _ (by decide +kernel)

end Census.Examples

public section

namespace Census.TernaryFactor
open Finset

@[expose] def square47 (j : ZMod 47) : F := if j ≠ 0 ∧ (∃ u : ZMod 47, u*u=j) then 1 else 0
@[expose] def periodic56 (j : ZMod 56) : F :=
  match j.val % 8 with
  | 2 | 6 => 1
  | 4 | 5 | 7 => 2
  | _ => 0

/-- The residue test alone permits these two nonconstant cyclic rows. -/
theorem flat_controls :
    (square47 0 ≠ square47 1 ∧ ∀ s : ZMod 47, ∑ i, square47 i * square47 (i-s) = 2) ∧
    (periodic56 0 ≠ periodic56 2 ∧ ∀ s : ZMod 56, ∑ i, periodic56 i * periodic56 (i-s) = 2) := by
  decide +kernel

/-- None of the 79 different length-fifty words admits an integral complementary factor. -/
theorem integral_obstructions :
    ∀ w ∈ (residuePairs.flatMap (fun q => [q.1,q.2])).eraseDups,
      ¬ ∃ x, Factor (digits (n := 50) w) x := by
  intro w hw e
  exact evenSingleExclusions.2.2.1 w hw ((factorReconstruction.2.2.2 _).mpr e)

/-- The length-five catalogue word is an example with either overall sign on its factor. -/
theorem positive_factor :
    let a := digits (n := 5) 156
    Factor a (fun j => -integralLetter (a j)) := by
  unfold Factor
  decide +kernel

/-- At five the reversing Frobenius recovers the common sign of an actual integral factor. -/
theorem signed_five :
    let a := digits (n := 5) 156
    Physical a (fun j => -integralLetter (a j)) :=
  factorReconstruction.2.2.1 5 2 (by decide) (by decide) (by decide) _ _ positive_factor

/-- Coefficients of an integral complementary factor with a zero entry. -/
@[expose] def signedEight (j : ZMod 8) : E :=
  match j.val with
  | 2 => ⟨-1,-1⟩
  | 3 => ⟨-2,-1⟩
  | 4 | 7 => ⟨1,1⟩
  | 5 => -1
  | 6 => 1
  | _ => 0

private def entries (s t u v w x y z : ZMod 3) (j : ZMod 8) : ZMod 3 :=
  match j.val with
  | 0 => s | 1 => t | 2 => u | 3 => v | 4 => w | 5 => x | 6 => y | _ => z

private def failsOdd (b : Word 8) : Bool :=
  decide (integralLag b 4 ≠ -4 ∨ integralLag b 1 ≠ -1 ∨ integralLag b 3 ≠ -1)

private theorem first_zero : ∀ t u v w x y z : ZMod 3,
    failsOdd (entries 0 t u v w x y z) = true := by decide +kernel

private theorem first_one : ∀ t u v w x y z : ZMod 3,
    failsOdd (entries 1 t u v w x y z) = true := by decide +kernel

private theorem first_two : ∀ t u v w x y z : ZMod 3,
    failsOdd (entries 2 t u v w x y z) = true := by decide +kernel

private theorem all_eight (s : ZMod 3) : ∀ t u v w x y z : ZMod 3,
    failsOdd (entries s t u v w x y z) = true := by
  rcases (by decide : ∀ c : ZMod 3, c=0 ∨ c=1 ∨ c=2) s with rfl | rfl | rfl
  · exact first_zero
  · exact first_one
  · exact first_two

/-- The word 01021122 has an integral complementary factor and no ternary mate. -/
theorem nonnative_eight : Factor (digits 6213) signedEight ∧
    ¬ ∃ b : Word 8, Pair (digits 6213) b := by
  constructor
  · unfold Factor
    decide +kernel
  · rintro ⟨b,h⟩
    have eq : entries (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) = b := by
      funext j
      rcases (by decide : ∀ i : ZMod 8, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7) j with
        h|h|h|h|h|h|h|h <;> subst j <;> rfl
    have bad := all_eight (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7)
    rw [eq] at bad
    have native (s : ZMod 8) (hs : s ≠ 0) :
        integralLag (digits 6213) s + integralLag b s = -2 :=
      (TernaryMate.native_iff _ _).mpr h s hs
    have forced (s : ZMod 8) (hs : s ≠ 0) : integralLag b s = -2-integralLag (digits 6213) s := by
      rw [← native s hs]; abel
    have four := forced 4 (by decide)
    have one := forced 1 (by decide)
    have three := forced 3 (by decide)
    rw [show (-2-integralLag (digits (n := 8) 6213) 4 : E) = -4 by decide +kernel] at four
    rw [show (-2-integralLag (digits (n := 8) 6213) 1 : E) = -1 by decide +kernel] at one
    rw [show (-2-integralLag (digits (n := 8) 6213) 3 : E) = -1 by decide +kernel] at three
    rcases of_decide_eq_true bad with d|d|d
    · exact d four
    · exact d one
    · exact d three

end Census.TernaryFactor
