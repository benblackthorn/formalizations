module

import Order25PrintedUnitGainNormalizationControls

public import Order25PrintedRowKernelFourierStatement
import Order25PrintedRowKernelFourierSolution
import Order25OriginalProjectiveKernelSubspace
import Order25LinesFourierKernel

/-! Use the Fourier matrix to test the rank in the row-kernel criterion. -/

public section

noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProjectiveRows
open LegendrePairs.Order25.FifthCensus renaming literalFourier_BH → actualFourierButson

open GapData (F)
open GapPair.Projected.FourierRigidity (literalMoves)
open GapPair.Projected.FourierRigidity.TableProjective (Moves Word wordClass)
open LegendrePairs.Order25.Lines
  (A Fourier Shift axis_card fourierShiftWord fourierShiftWord_moves normal)

private theorem actualFourierReading : ReadsOriginal standardFourierSquare (A Fourier) := by
  intro i j
  rfl

private theorem actualFourierMoves (g : Axis) :
    literalMoves (normal (A Fourier)) (fourierShiftWord g) := by
  obtain ⟨hv, R, a, h⟩ := fourierShiftWord_moves g
  have step (i j : Axis) :
      normal (A Fourier) (R i) j = normal (A Fourier) i j + fourierShiftWord g j := by
    unfold normal
    rw [h i j, h i (0,0), hv]
    ring
  exact ⟨fun i => ⟨R i, step i⟩, fun j => ⟨R.symm j, fun t => by
    simpa only [Equiv.apply_symm_apply] using step (R.symm j) t⟩⟩

private def fourierKernelWord (g : Axis) : rowKernelSubspace (A Fourier) :=
  ⟨fourierShiftWord g, actualFourierMoves g⟩

private theorem fourierKernelWord_injective : Function.Injective fourierKernelWord := by
  intro g h eq
  have hword : fourierShiftWord g = fourierShiftWord h := congrArg Subtype.val eq
  apply Prod.ext
  · simpa [fourierShiftWord] using congrFun hword (0,1)
  · simpa [fourierShiftWord] using congrFun hword (1,0)

private theorem actualFourierCard : Nat.card (OriginalRowKernel (A Fourier)) = 25 := by
  refine (Nat.card_congr (projectiveKernelEquiv (A Fourier))).trans ?_
  apply le_antisymm (rowKernelSubspace_card_le (A Fourier))
  calc
    25 = Nat.card Axis :=
      (show Nat.card Axis = 25 by
        simpa only [Nat.card_eq_fintype_card] using axis_card).symm
    _ ≤ Nat.card ↥(rowKernelSubspace (A Fourier)) :=
      Nat.card_le_card_of_injective fourierKernelWord fourierKernelWord_injective

/-- The original Fourier array meets the exact order-25 premise of the universal theorem. -/
theorem originalRowKernelFourier_instance :
    butson standardFourierSquare ∧ ReadsOriginal standardFourierSquare (A Fourier) ∧
    Nat.card (OriginalRowKernel (A Fourier)) = 25 ∧
    ordinary standardFourierSquare standardFourierSquare ∧
    (∃ P : Axis →ₗ[F] Word, Function.Injective P ∧
      ∀ v : Word, (∃ x : Axis, P x = v) ↔ v (0,0) = 0 ∧ Moves (A Fourier) (wordClass v)) := by
  have physicalNative := (originalRowKernelFourierNative.2
    standardFourierSquare actualFourierButson (A Fourier) actualFourierReading).2.2.1
      actualFourierCard
  have physicalProtected := (originalRowKernelFourier.2
    standardFourierSquare actualFourierButson (A Fourier) actualFourierReading).2.2.1
      actualFourierCard
  exact ⟨actualFourierButson, actualFourierReading, actualFourierCard,
    physicalNative.1, physicalProtected.2.1⟩

private theorem actualFourier_not_rankOne :
    ¬ ∃ P : F →ₗ[F] Word, Function.Injective P ∧
      ∀ v : Word, (∃ x : F, P x = v) ↔ v (0,0) = 0 ∧ Moves (A Fourier) (wordClass v) := by
  classical
  rintro ⟨P, _, hP⟩
  have onto (g : Axis) : ∃ x : F, P x = fourierShiftWord g :=
    (hP _).mpr ⟨rowKernelVector_anchor (A Fourier) (fourierKernelWord g),
      anchored_subspace_word_moves (A Fourier) (fourierKernelWord g)⟩
  choose back hb using onto
  have back_inj : Function.Injective back := by
    intro g h eq
    apply fourierKernelWord_injective
    apply Subtype.ext
    change fourierShiftWord g = fourierShiftWord h
    exact (hb g).symm.trans ((congrArg P eq).trans (hb h))
  have hc := Nat.card_le_card_of_injective back back_inj
  have hf : Nat.card F = 5 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [(show Nat.card Axis = 25 by
    simpa only [Nat.card_eq_fintype_card] using axis_card), hf] at hc
  exact (show ¬ (25 : ℕ) ≤ 5 by decide) hc

/-- Replacing the two-dimensional plane by the span of one generator is false. -/
theorem rank_one_kernel_implication_refuted :
    ¬ (∀ H : Square, butson H → ∀ e : Axis → Word, ReadsOriginal H e →
      Nat.card (OriginalRowKernel e) = 25 →
        ∃ P : F →ₗ[F] Word, Function.Injective P ∧
          ∀ v : Word, (∃ x : F, P x = v) ↔ v (0,0) = 0 ∧ Moves e (wordClass v)) := by
  intro h
  exact actualFourier_not_rankOne
    (h standardFourierSquare actualFourierButson (A Fourier) actualFourierReading actualFourierCard)

end LegendrePairs.Order25.FifthCensus.ProjectiveRows
end
