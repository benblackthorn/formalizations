module

public import BHT4DisplayStatement
public import BHT4TowerLevel
public import BHP3LiteralSeed
public import BHC5CurveOrdered
public import BHC5TowerLevel

import BHT4DisplaySolution
import BHT4PhysicalGroup
import BHC5PhysicalCurveAxis
import BHC5CurveRowsPhysical
import BHC5Multiples

public section

noncomputable section
open BHP3Rect BHP3Rect.Gauss BHT4Block.Physical
open BHP3Rect.Numbered (fifthRoot printed_primitive)
open Butson.OrderedFive
namespace Butson.SheetMeasure.CurveOrdered.DisplayClock

/-- Tensor powers of the displayed order-ten matrix inflated in every position. -/
@[expose] def ordinary (q : ℕ) (ξ : ℂ) (r : ℕ) :
    Matrix (Word q r) (Word q r) ℂ :=
  Matrix.of fun i j => ∏ t : Fin r,
    (Display.board (i t).1 (j t).1 * ξ ^ ((i t).2 * (j t).2).val)

theorem cell (i j : Axis) :
    seedInput (Integral.powers fifthRoot printed_primitive.pow_eq_one) i j =
      Display.board i j := by
  have h := congrArg (fun A : Matrix (BHT4Printed.Word 1) (BHT4Printed.Word 1) ℂ =>
    A (fun _ => i) (fun _ => j)) (BHT4Printed.physical_power 1)
  have hd : Display.board i j = Level.seed fifthRoot printed_primitive i j := by
    change (∏ _t : Fin 1, Display.board i j) =
      ∏ _t : Fin 1, Level.seed fifthRoot printed_primitive i j at h
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] using h
  rw [hd, BHP3Rect.Numbered.read_seed]; rfl

theorem family (q : ℕ) (ξ : ℂ) :
    (fun r => tower q r (Integral.powers fifthRoot printed_primitive.pow_eq_one) ξ) =
      ordinary q ξ := by
  funext r
  apply Matrix.ext
  intro i j
  simp only [tower, ordinary, Matrix.of_apply, cell]

theorem physical_family (q : ℕ) [NeZero q] (ξ : ℂ) :
    ordinary q ξ = fun r => Physical.tower q r
      (Integral.powers fifthRoot printed_primitive.pow_eq_one) ξ := by
  rw [← family q ξ]; rfl

private theorem read_both {I : ℕ → Type} [∀ r, Fintype (I r)] {b : ℝ}
    {A : ∀ r, Matrix (I r) (I r) ℂ}
    (h : FifthInflation.both (I := I)
      (BHT4Block.Physical.dimension (C fifthRoot printed_primitive))
      (BHT4Block.Physical.dimension (G fifthRoot printed_primitive)) b A) :
    rationalShare (I := I) (directSize (C fifthRoot printed_primitive))
      (directSize (G fifthRoot printed_primitive)) b A := by
  rw [physical_size _ (C_closed fifthRoot printed_primitive),
      physical_size _ (G_closed fifthRoot printed_primitive)]
  intro a
  simp only [CurveRows.defects_eq]
  exact (h.2 a).2

/-- One common bare coefficient. The divisor is chosen before the clock root. -/
theorem clocked :
    let c := directSize (C fifthRoot printed_primitive)
    let g := directSize (G fifthRoot printed_primitive)
    ∃ bH : ℝ, 0 < bH ∧
      rationalShare (I := BHT4Block.Tower.Word) c g bH
        BHT4Printed.power ∧
      ∀ (q : ℕ) [NeZero q], 5 ∣ q →
        ∃ m : ℕ, 0 < m ∧ m ∣ q ∧
          ∀ (ξ : ℂ), IsPrimitiveRoot ξ q →
            (∀ r : ℕ, 0 < r → IsLeast (CurveRows.attainable (ordinary q ξ r)) q) ∧
            rationalShare (I := Word q) c g (bH / (m : ℝ)) (ordinary q ξ) := by
  intro c g
  obtain ⟨bH, pos, bare, more⟩ :=
    FifthInflation.fifth_fourier_inflation fifthRoot printed_primitive
  refine ⟨bH, pos, ?_, ?_⟩
  · have e : BHT4Printed.power = BHT4Block.Tower.matrix fifthRoot printed_primitive :=
      funext BHT4Printed.physical_power
    rw [e]
    exact read_both (I := BHT4Block.Tower.Word) bare
  intro q inst div
  obtain ⟨m, mp, md, roots⟩ := more q div
  refine ⟨m, mp, md, ?_⟩
  intro ξ hξ
  obtain ⟨least, share⟩ := roots ξ hξ
  rw [physical_family q ξ]
  refine ⟨?_, read_both (I := Word q) share⟩
  intro r hr
  rw [CurveRows.attainable_eq]
  exact least r hr

end Butson.SheetMeasure.CurveOrdered.DisplayClock
