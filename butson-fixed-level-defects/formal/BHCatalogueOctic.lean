module

public import BHOcticPhase
public import BHCatalogueProofStatement
import BHC5LiteralClock
import BHP7LiteralRoot

/-! The positive eighth root fixes the sign convention in both fields.
Swapping two rows negates and conjugates their phase equation. -/

public section

noncomputable section
namespace BHCatalogue

open BHPrintedPair.P8 (positive atFirst)
open Butson.FourierLetter (tone tone_add)
open Butson.SheetMeasure.Partial (tone_neg)
open scoped ComplexConjugate

/-- The precise primitive root used by the printed tables. -/
theorem primitive : IsPrimitiveRoot (positive 8) 8 :=
  Butson.EightGap.Spin.Digits.Six.literalRoot_primitive

/-- Reduction modulo eight is valid in the row products. -/
theorem ratio (e : Board) (i k j : I) :
    matrix e i j * conj (matrix e k j) = positive 8 ^ (e i j - e k j).val := by
  change tone (positive 8) (e i j) * conj (tone (positive 8) (e k j)) =
    tone (positive 8) (e i j - e k j)
  rw [tone_neg primitive, sub_eq_add_neg, tone_add primitive]

export BHOcticPhase (square fourth)

/-- It suffices to identify the two systems on strictly ordered pairs of rows. -/
theorem system_of_ordered {K : Type} [Field K] (real : Bool) (h : K) (e : Board)
    (σ : K →+* ℂ) (fixed : ∀ x, conj (σ x) = σ x)
    (test : ∀ (X : Matrix I I K) (i k : I),
      (∑ j, matrix e i j * conj (matrix e k j) * (σ (X i j) - σ (X k j))) = 0 ↔
      ∀ t, row real h e i k t X = 0) :
    system real h e = atFirst σ (matrix e) 0 := by
  ext X
  constructor
  · rintro ⟨col, axis, checks⟩
    refine ⟨?_, col, axis⟩
    intro i k ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact (test X i k).mpr (checks i k lt)
    · have rev := congrArg (fun z : ℂ => -conj z) ((test X k i).mpr (checks k i gt))
      simp only [map_sum, map_mul, map_sub, starRingEnd_self_apply, fixed, map_zero,
        neg_zero, ← Finset.sum_neg_distrib] at rev
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) rev
      ring
  · rintro ⟨physical, col, axis⟩
    exact ⟨col, axis, fun i k lt => (test X i k).mp (physical i k lt.ne)⟩

end BHCatalogue
end
