module

public import ButsonQuinticPrinted
public import BHPrintedPairStatements
import BHPrintedPairRanks
import BHPrintedPairClock
import BHPrintedPairRecenter
import BHP12BlockPowers

public section

namespace BHPrintedPair.Transfer.Quintic

open Butson.Quintic
open Butson.FifthInflation (ordinary)
open BHP3Rect.Numbered (rows)
open Butson.LinearDephase (anchored)

/-- In both definitions it is the outer row label that chooses the permutation. -/
theorem every_profile (P : Profile) : matrix P = P12.board P := by
  apply Matrix.ext
  intro i j
  exact character 5 (i.1 * j.1 + i.2 * P i.1 j.2)

theorem distinguished : P12.board J = P12.J := by
  have at_one : ∀ s j : P12.F, J s j = (show P12.F from P12.swapAtOne s j) := by
    decide
  apply Matrix.ext
  intro i j
  change P12.root ^ (i.1 * j.1 + i.2 * J i.1 j.2).val =
    P12.root ^ (i.1 * j.1 + i.2 * (show P12.F from P12.swapAtOne i.1 j.2)).val
  rw [at_one]

theorem word (P : Profile) (r : ℕ) :
    ordinary (matrix P) r = P12.ordinary (P12.board P) r := by
  rw [every_profile]; rfl

theorem move_mark {K : Type} [Field K] (σ : K →+* ℂ) (P : Profile) (r : ℕ)
    (o : Fin r → Index) :
    P8.firstRank σ (P12.ordinary (P12.board P) r) o = P12.markedDim σ (P12.board P) r := by
  let A := P12.ordinary (P12.board P) r
  have e (p : Fin r → Index) : P8.firstRank σ A p =
      Module.finrank K ↥(rows σ A ⊓ anchored K p) := by
    let T := rows σ A ⊓ anchored K p
    have h : P8.atFirst σ A p = (T : Set _) := rfl
    rw [P8.firstRank, h, Submodule.span_eq]
  have ne : (Fintype.card Index : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have inv : BHP12Block.back (((Fintype.card Index : ℂ)⁻¹)^r) A * A = 1 :=
    BHP12Block.inverses P r (BHP12Block.board P) (Or.inr rfl)
  change P8.firstRank σ A o = P8.firstRank σ A (P12.zeroWord r)
  rw [e o, e (P12.zeroWord r)]
  exact moving_rank σ (pow_ne_zero r (inv_ne_zero ne)) inv o _

theorem real (P : Profile) (r : ℕ) : R P r = P12.R (P12.board P) r := by
  rw [R, word, full]; rfl

theorem rational (P : Profile) (r : ℕ) : S P r = P12.S (P12.board P) r := by
  rw [S, word, full]; rfl

theorem real_mark (P : Profile) (r : ℕ) (o : Fin r → Index) :
    R' P r o = (P12.markedDim Complex.ofRealHom (P12.board P) r : ℝ) := by
  rw [R', word, marked, move_mark]; rfl

theorem rational_mark (P : Profile) (r : ℕ) (o : Fin r → Index) :
    S' P r o = (P12.markedDim (Rat.castHom ℂ) (P12.board P) r : ℝ) := by
  rw [S', word, marked, move_mark]; rfl

theorem every_gap (P : Profile) : printedGap P = P12.density (P12.board P) := by
  funext r
  rw [printedGap, real, rational]; rfl

end BHPrintedPair.Transfer.Quintic
