module

public import Order25GapPairStripPull
import Order25LinesEntries
import Order25GapPairRational

public section

/- Use the same mark on both axes and a common vector at all four Galois embeddings for the
rational equations. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone tone_sub tone_unit)
open scoped ComplexConjugate

/-- All four nonzero exponent multipliers impose their weighted equations on the same modes. -/
@[expose]
def Common (d : Sheet) (x : Modes) : Prop := ∀ w : F, w ≠ 0 → Visible d w x

variable {K : Type} [Field K] [Algebra K ℂ]

/-- Extend the velocities to complex scalars and take blockwise Fourier coefficients. -/
@[expose]
def inspect (X : Motion K) : Modes := pack (extend (algebraMap K ℂ) (Matrix.of X))

theorem eqs_visible (d : Sheet) (w : F) (hw : w ≠ 0) (X : Motion K) :
    Matrix.of X ∈ eqs (algebraMap K ℂ) (raw d w) ↔ Visible d w (inspect X) := by
  obtain ⟨gr,gc⟩ := grams d w hw
  have flat (i j : Axis) : raw d w i j * conj (raw d w i j) = 1 :=
    tone_unit (w * matrix d i j)
  unfold inspect
  rw [eqs_iff_rows,← fixed_iff d w hw]
  let Y := extend (algebraMap K ℂ) (Matrix.of X)
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    exact congrFun ((act_row (raw d w) Y i).trans
      ((congrArg (restore (raw d w) i) (h i).symm).trans (restore_coeff _ gc flat i _))) j
  · intro h i
    have e := congrArg (fun Z : V => Z i) h
    change actOn (raw d w) Y i = Y i at e
    rw [act_row] at e
    exact (congrArg (coeff (raw d w) i) e.symm).trans (coeff_restore _ gr flat i _)

theorem original_test (d : Sheet) (X : Motion K) :
    (∀ i r : Axis, i ≠ r → residual phase (matrix d) X i r = 0) ↔
    Visible d 1 (inspect X) := by
  rw [← eqs_visible d 1 one_ne_zero X]
  have row (i r : Axis) :
      residual phase (matrix d) X i r =
        rowValue (algebraMap K ℂ) (raw d 1) (Matrix.of X) i r := by
    unfold residual rowValue
    refine Finset.sum_congr rfl fun j _ => ?_
    change tone (matrix d i j - matrix d r j) * algebraMap K ℂ (X i j-X r j) =
      tone (1*matrix d i j) * conj (tone (1*matrix d r j)) *
        (algebraMap K ℂ (X i j)-algebraMap K ℂ (X r j))
    rw [one_mul,one_mul,tone_sub,map_sub]
  constructor
  · intro h i r ne
    exact (row i r).symm.trans (h i r ne)
  · intro h i r ne
    exact (row i r).trans (h i r ne)

/-- Sum rational velocity differences for columns with prescribed exponent difference v. -/
def batches (d : Sheet) (X : Motion ℚ) (i r : Axis) (v : F) : ℚ :=
  ∑ j, if matrix d i j-matrix d r j=v then X i j-X r j else 0

theorem rational_test (d : Sheet) (X : Motion ℚ) :
    Visible d 1 (inspect X) ↔ Common d (inspect X) := by
  have all (w : F) (hw : w ≠ 0) :
      Visible d w (inspect X) ↔ ∀ i r, four (batches d X i r)=(0,0,0,0) := by
    rw [← eqs_visible d w hw X,rows_iff]
    have item (i r : Axis) :
        rowValue (algebraMap ℚ ℂ) (raw d w) (Matrix.of X) i r =
          sumAt (Rat.castHom ℂ) (batches d X i r) w := by
      unfold rowValue sumAt batches
      simp only [map_sum,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (matrix d i j-matrix d r j)]
      · rw [ite_eq_left rfl,map_sub]
        change tone (w*matrix d i j) * conj (tone (w*matrix d r j)) *
          ((Rat.castHom ℂ) (X i j)-(Rat.castHom ℂ) (X r j)) = _
        rw [mul_sub w (matrix d i j) (matrix d r j),tone_sub]
      · intro t _ ne
        rw [ite_eq_right (Ne.symm ne),map_zero,mul_zero]
      · simp
    simp only [item,fun x => four_read (Rat.castHom ℂ) x w hw,rational_four w hw]
  constructor
  · intro e w hw
    exact (all w hw).mpr ((all 1 one_ne_zero).mp e)
  · exact fun h => h 1 one_ne_zero

theorem at_marks (z : Params) (c : Axis) (U : Motion ℝ) (V₀ : Motion ℚ) :
    (U ∈ velocities ℝ phase (shifted z) c ↔
      Visible (small z) 1 (inspect U) ∧ (∀ j, U c j = 0) ∧ ∀ i, U i c = 0) ∧
    (V₀ ∈ velocities ℚ phase (shifted z) c ↔
      Common (small z) (inspect V₀) ∧ (∀ j, V₀ c j = 0) ∧ ∀ i, V₀ i c = 0) := by
  rw [← shifted_slot z]
  constructor
  · change ((∀ i r, i ≠ r → residual phase (matrix (small z)) U i r = 0) ∧
      (∀ j, U c j = 0) ∧ ∀ i, U i c = 0) ↔ _
    rw [original_test]
  · change ((∀ i r, i ≠ r → residual phase (matrix (small z)) V₀ i r = 0) ∧
      (∀ j, V₀ c j = 0) ∧ ∀ i, V₀ i c = 0) ↔ _
    rw [original_test,rational_test]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
