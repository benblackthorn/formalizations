module

public import CensusRoots
public import FactorRigidity
public import ScalarTimeStatement

import IntegralMateResults
import QuotientLagSymmetry
import PermutationCongruence
import ScalarTimeNorm

public section

/-! Concrete instances of the arithmetic obstructions and an integral factor that does not
arise from a ternary mate. -/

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

/-- The literal length-50 frame is in its own excluded fibre. -/
theorem frame50 :
    ∃ a b : Word 50, sameColumns a (digits 690939933050246226401647) 25 ∧
      sameColumns b (digits 716899244775452140297367) 25 ∧ ¬ Pair a b := by
  let a := digits (n := 50) 690939933050246226401647
  let b := digits (n := 50) 716899244775452140297367
  have ha : sameColumns a a 25 := fun _ => Or.inl ⟨rfl, rfl⟩
  have hb : sameColumns b b 25 := fun _ => Or.inl ⟨rfl, rfl⟩
  exact ⟨a, b, ha, hb, fibreFifty a b ha hb⟩

/-- The encoded length-56 representative lies in the excluded width-28 fibre. -/
theorem frame56 :
    ∃ a b : Word 56, sameColumns a (digits 341593602024513711311556803) 28 ∧
      sameColumns b (digits 381176908778380991165688161) 28 ∧ ¬ Pair a b := by
  let a := digits (n := 56) 341593602024513711311556803
  let b := digits (n := 56) 381176908778380991165688161
  have ha : sameColumns a a 28 := fun _ => Or.inl ⟨rfl, rfl⟩
  have hb : sameColumns b b 28 := fun _ => Or.inl ⟨rfl, rfl⟩
  exact ⟨a, b, ha, hb, fibreFiftySix a b ha hb⟩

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

/-- A nonconstant word and a nonidentity rotation at length five. -/
theorem fiveCycle :
    let w : Word 5 := fun j => j.val
    let σ : Equiv.Perm (ZMod 5) := Equiv.addLeft 1
    let p := ∑ j, integralLetter (w j) * star (integralLetter (w (σ j)))
    (p.re : ZMod 3) = 2 ∧ (p.im : ZMod 3) = 0 :=
  permutationCongruence (ZMod 5) (fun j => j.val) (Equiv.addLeft 1)

/-- At the smallest length, the word with exponents 1 and 2 is its own mate. -/
theorem scalarPairAtTwo :
    let b := digits (n := 2) 7
    Pair b b ∧
      (TimeNorm.scalarRow 1 b 1 : IntegralEisenstein) =
        TimeNorm.conv (TimeNorm.reduced b) (TimeNorm.cj (TimeNorm.reduced b)) 1 - 1 ∧
      TimeNorm.corr (TimeNorm.reduced b) 1 - 2 = TimeNorm.residualSeries 1 b 1 := by
  let b := digits (n := 2) 7
  have hb := IntegralMates.Examples.normalizedPairAtTwo.1
  have hp := IntegralMates.Examples.normalizedPairAtTwo.2
  refine ⟨hp, ?_, ?_⟩
  · simpa using TimeNorm.scalarIntegrality 2 1 (by decide) b hb 1
  · simpa using TimeNorm.scalarComplement 2 1 (by decide) b b hb hb hp 1

/-- The scalar time row of the displayed normalized word has squared length 270. -/
theorem scalarBoundaryTransfer :
    let b := digits (n := 47) 25113393879526202224014
    let h := fun i => TimeNorm.corr (TimeNorm.reduced b) i - 32
    TimeNorm.conv h (TimeNorm.rev h) 0 - 11520 = (270 : IntegralEisenstein) := by
  let b := digits (n := 47) 25113393879526202224014
  have hb : ∑ j, integralLetter (b j) = -1 := by decide +kernel
  have eq := (((TimeNorm.scalarTimeNorm 47 16 (by decide)).1 b hb).2 0).symm
  have good : ∑ j, TimeNorm.scalarRow 16 b j ^ 2 = 270 := by decide +kernel
  norm_num at eq ⊢
  refine eq.trans ?_
  simp only [← sq]
  exact_mod_cast good

end Census.Examples

namespace Census.TernaryFactor

open Finset

/-- Coefficients of an integral complementary factor with a zero entry. -/
@[expose] def signedEight (j : ZMod 8) : IntegralEisenstein :=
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
    rw [show (-2-integralLag (digits (n := 8) 6213) 4 : IntegralEisenstein) = -4 by
      decide +kernel] at four
    rw [show (-2-integralLag (digits (n := 8) 6213) 1 : IntegralEisenstein) = -1 by
      decide +kernel] at one
    rw [show (-2-integralLag (digits (n := 8) 6213) 3 : IntegralEisenstein) = -1 by
      decide +kernel] at three
    rcases of_decide_eq_true bad with d|d|d
    · exact d four
    · exact d one
    · exact d three

end Census.TernaryFactor
