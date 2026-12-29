module

public import ButsonLevelSolution
public import BHMainRelativeSolution
public import BHT1FourierWitness
public import BHP2FiniteSolution
public import BHT11PrescribedWitness
import BHT1TensorSolution

/-! Concrete instances of the comparison theorems. -/

public section

namespace BHMainRelative.Solution
open BHT11Levels (exceptional)

theorem atLevelFive :
    sInf (shares 5) = 0 ∧ ∃ x ∈ shares 5, x < 1 := by
  have h : ¬ exceptional 5 := by unfold exceptional; decide
  have e := (ButsonDefectLevel.fixedLevelInfima 5 (by decide)).1
  rw [ite_eq_right h] at e
  have nonempty := (printed_claim 5 (by decide)).1
  refine ⟨e, exists_lt_of_csInf_lt nonempty ?_⟩
  rw [e]
  exact zero_lt_one

end BHMainRelative.Solution

namespace BHT1FourierWitness
open Butson.TensorScale
open Butson.TensorScale.Literal

theorem binaryBoard :
    board false false = 1 ∧ board true true = -1 ∧
    BHT1TensorStatement.Indexed
      (BHT1TensorStatement.cyclic 2 board (BHT1TensorStatement.joint 2 board))
      (BHT1TensorStatement.pair board) origin := by
  refine ⟨two.1, two.2.1, ?_⟩
  have native := (BHT1TensorStatement.Solution.printed_claim
    Bool 2 board (by decide) (by decide) power_two orthogonal).1.1 origin
  have conforming := (ButsonDefectLevel.tensorIndexLaw
    Bool 2 board (by decide) (by decide) power_two orthogonal).1.1 origin
  exact ⟨native.1, conforming.2⟩

end BHT1FourierWitness

namespace BHP2Finite.Printed.Solution

theorem levelEighteen :
    ∃ x : (ℕ → ℝ), Filter.Tendsto x Filter.atTop (nhds (0 : ℝ)) ∧
      (∀ n : ℕ, realized 18 (x n)) := by
  exact ButsonDefectLevel.alternatingGroupConstruction.2.2 18 (by decide)

end BHP2Finite.Printed.Solution

namespace BHT11Prescribed.Witness
open BHT11Amplify (full)
open BHT11FifthGap (Axis board marked)
open BHT11FifthGap.Explicit (model full_named)

theorem levelFiveClock :
    ∃ H : Matrix BHT11FifthGap.Base BHT11FifthGap.Base ℂ,
      Fintype.card BHT11FifthGap.Base = 25 ∧ (∀ i j, H i j ^ 5 = 1) ∧
      BHT11Amplify.hadamard H ∧
      (marked Complex.ofRealHom H, marked (Rat.castHom ℂ) H) = (64, 40) ∧
      Fintype.card (Axis 1) = 125 ∧
      625 * full Complex.ofRealHom (board H 1) =
        625 * full (Rat.castHom ℂ) (board H 1) + 24 * 125^2 := by
  obtain ⟨H, base, fifth, gram, mark, clocks⟩ := ButsonDefectLevel.leastAlphabet.2
  have size : Fintype.card (Axis 1) = 125 := (full_named 1).1.trans (by decide)
  have gap := clocks 1
  rw [size] at gap
  exact ⟨H, base, fifth, gram, mark, size, gap⟩

end BHT11Prescribed.Witness
