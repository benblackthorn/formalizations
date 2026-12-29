module

public import BHC5DisplayStatement
import BHT4DisplaySolution
import BHT4PhysicalGroup
import BHC5DisplayClock
import BHC5PhysicalCurveAxis
import BHC5CurveOrdered
import BHC5TowerBalance
import BHC5TowerLevel

public section

namespace BHC5Printed
open BHP3Rect.Numbered (fifthRoot printed_primitive)
open BHT4Block.Physical (C G dimension C_closed G_closed)
open Butson.SheetMeasure


private theorem same_clock (q r : ℕ) [NeZero q] :
    ordinary q r = Physical.tower q r
      (BHP3Rect.Integral.powers fifthRoot printed_primitive.pow_eq_one) (positive q) := by
  exact congrFun (CurveOrdered.DisplayClock.physical_family q (positive q)) r

private theorem exact_level {q r : ℕ} [NeZero q] (h : 5 ∣ q)
    (least : IsLeast (CurveRows.attainable (ordinary q r)) q) :
    IsLeast (levels (ordinary q r)) q := by
  have clock_primitive : IsPrimitiveRoot (positive q) q :=
    Complex.isPrimitiveRoot_exp q (NeZero.ne q)
  have bh : butson q (ordinary q r) := by
    rw [same_clock]
    exact ⟨fun i j => Physical.tower_upper printed_primitive clock_primitive h i j,
      (Physical.tower_balanced printed_primitive clock_primitive h r).rows⟩
  constructor
  · refine ⟨Nat.pos_of_ne_zero (NeZero.ne q), fun _ => 1, fun _ => 1, ?_, ?_, ?_⟩
    · intro i
      simp
    · intro j
      simp
    · have e : Matrix.of (fun i j => (1 : ℂ) * ordinary q r i j * 1) = ordinary q r := by
        ext i j
        simp
      rw [e]
      exact bh
  · intro k hk
    obtain ⟨hkpos, u, v, hu, hv, phased⟩ := hk
    exact least.2 ⟨hkpos, u, v, hu, hv, phased.1⟩

private theorem read_share {ι : ℕ → Type} [∀ r, Fintype (ι r)]
    (A : ∀ r, Matrix (ι r) (ι r) ℂ) (a : ∀ r, ι r) (b : ℝ)
    (h : CurveOrdered.rationalShare (I := ι)
      (CurveOrdered.directSize (C fifthRoot printed_primitive))
      (CurveOrdered.directSize (G fifthRoot printed_primitive)) b A) :
    share (ι := ι) A a b := by
  have hc : dimension (C fifthRoot printed_primitive) =
      CurveOrdered.directSize (C fifthRoot printed_primitive) :=
    (CurveOrdered.physical_size _ (C_closed fifthRoot printed_primitive)).symm
  have hg : dimension (G fifthRoot printed_primitive) =
      CurveOrdered.directSize (G fifthRoot printed_primitive) :=
    (CurveOrdered.physical_size _ (G_closed fifthRoot printed_primitive)).symm
  unfold share
  rw [BHT4Printed.c_read, BHT4Printed.g_read, hc, hg]
  exact h a

/-- The common coefficient and physical least levels, with arbitrary marks. -/
theorem all_marks :
    ∃ bH : ℝ, 0 < bH ∧
      (∀ a : ∀ r, BHT4Printed.Word r,
        share (ι := BHT4Printed.Word) BHT4Printed.power a bH) ∧
      ∀ (q : ℕ) [NeZero q], 5 ∣ q →
        ∃ m : ℕ, 0 < m ∧ m ∣ q ∧
          (∀ r : ℕ, 0 < r → IsLeast (levels (ordinary q r)) q) ∧
          ∀ a : ∀ r, Word q r,
            share (ι := Word q) (ordinary q) a (bH / (m : ℝ)) := by
  obtain ⟨bH, hb, bare, clocks⟩ := CurveOrdered.DisplayClock.clocked
  refine ⟨bH, hb, fun a => read_share (ι := BHT4Printed.Word)
    BHT4Printed.power a bH bare, ?_⟩
  intro q nq hq
  have clock_primitive : IsPrimitiveRoot (positive q) q :=
    Complex.isPrimitiveRoot_exp q (NeZero.ne q)
  obtain ⟨m, hm, div, all⟩ := clocks q hq
  obtain ⟨least, lim⟩ := all (positive q) clock_primitive
  exact ⟨m, hm, div, fun r hr => exact_level hq (least r hr),
    fun a => read_share (ι := Word q) (ordinary q) a (bH / (m : ℝ)) lim⟩

theorem answer : statement := by
  obtain ⟨bH, hb, bare, clocks⟩ := all_marks
  refine ⟨bH, hb, bare BHT4Printed.first, ?_⟩
  intro q nq hq
  obtain ⟨m, hm, div, least, lim⟩ := clocks q hq
  exact ⟨m, hm, div, least, lim (first q)⟩

end BHC5Printed
