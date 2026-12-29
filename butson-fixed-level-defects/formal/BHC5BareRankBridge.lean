module

public import BHC5Numbered

import BHT4TowerDefects
import BHP3StackTangent

public section

/- Transfer the actual unextended fifth-root tensor through its own
ordered row equations. Its ranks come from the existing C and G
diagonal actions, with no Fourier-coordinate identification. -/

noncomputable section
open BHP3Rect BHP3Rect.Square BHP3Rect.Rows BHP3Rect.Stack
open BHT4Block.Physical
open scoped ComplexConjugate
namespace Butson.SheetMeasure.FifthInflation

open LocalVolume.Hilbert
open BHT4Block

private theorem equal_rows {K : Type} [Field K] (σ : K →+* ℂ)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) (r : ℕ) :
    Numbered.rows σ (Tower.matrix ζ hζ r) =
      Stack.tangent σ (Paired.phase ζ hζ) (Tower.exponent r) := by
  rw [← Tower.entries_eq ζ hζ r]
  let χ := Paired.phase ζ hζ
  let A := Tower.exponent r
  change Numbered.rows σ (Level.entries χ A) = Stack.tangent σ χ A
  apply Submodule.ext
  intro X
  rw [Stack.tangent_iff]
  change (∀ i k, i ≠ k →
      (∑ j, Level.entries χ A i j * conj (Level.entries χ A k j) *
        (σ (X i j) - σ (X k j))) = 0) ↔
    (∀ i k, i ≠ k →
      (∑ j, χ.val (1 * (A i j - A k j)) * (σ (X i j) - σ (X k j))) = 0)
  have coefficient (i k j : Tower.Word r) :
      χ.val (A i j) * conj (χ.val (A k j)) =
        χ.val (A i j - A k j) := by
    rw [phase_conj, ← χ.add, sub_eq_add_neg]
  simp only [Level.entries, Matrix.of_apply, coefficient, one_mul]

theorem bare_rank_transfer (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) (r : ℕ) :
    (Module.finrank ℝ (Numbered.rows Complex.ofRealHom (Tower.matrix ζ hζ r)) : ℝ) =
        seed (C ζ hζ) r ∧
    (Module.finrank ℚ (Numbered.rows (Rat.castHom ℂ) (Tower.matrix ζ hζ r)) : ℝ) =
        seed (G ζ hζ) r := by
  rw [equal_rows Complex.ofRealHom ζ hζ r, equal_rows (Rat.castHom ℂ) ζ hζ r]
  exact ⟨congrArg (fun n : ℕ => (n : ℝ)) (Tower.real_full ζ hζ r),
    congrArg (fun n : ℕ => (n : ℝ)) (Tower.rational_full ζ hζ r)⟩

theorem bare_mark_transfer (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)
    (r : ℕ) (a : Tower.Word r) :
    ((Numbered.defects (Tower.matrix ζ hζ r) a).1 : ℝ) = primed 1 (seed (C ζ hζ)) r ∧
    ((Numbered.defects (Tower.matrix ζ hζ r) a).2 : ℝ) = primed 1 (seed (G ζ hζ)) r := by
  have h := Tower.actual_defects ζ hζ r a
  simp only [Tower.gauge_at_order] at h
  exact h

end Butson.SheetMeasure.FifthInflation
end
