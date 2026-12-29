module

public import Order25PrintedRowKernelFourierStatement
import Order25PrintedUnitGainNormalizationSolution
import Order25LinesRecognition

/-! Use two gains of −1 to show why common rescaling may be needed. -/

public section

namespace LegendrePairs.Order25.FifthCensus

open ProjectiveRows (standardFourierSquare)

theorem literalFourier_BH : butson standardFourierSquare :=
  (Lines.chart_decodes Lines.Fourier).physical.1

private theorem minusOne_unit : unitGain (fun _ : Axis => (-1 : ℂ)) := by
  intro i
  simp

private theorem minusOne_pair (i j : Axis) :
    standardFourierSquare i j =
      standardFourierSquare ((Equiv.refl Axis) i) ((Equiv.refl Axis) j) * (-1) * (-1) := by
  simp

private theorem minusOne_not_fifth : (-1 : ℂ) ^ 5 ≠ 1 := by
  norm_num

/-- Actual Fourier board, original identity permutations, and both gains
literally −1. They are unit gains but neither is a fifth root. -/
theorem printedUnitGainNormalization_fourier :
    butson standardFourierSquare ∧
    unitGain (fun _ : Axis => (-1 : ℂ)) ∧
    (∀ i j : Axis, standardFourierSquare i j =
      standardFourierSquare ((Equiv.refl Axis) i) ((Equiv.refl Axis) j) * (-1) * (-1)) ∧
    (-1 : ℂ) ^ 5 ≠ 1 ∧
    (∀ i j : Axis, ((fun _ : Axis => (-1 : ℂ)) i *
      (fun _ : Axis => (-1 : ℂ)) j) ^ 5 = 1) ∧
    ∃ z : ℂ, z ≠ 0 ∧ ((-1 : ℂ) * z) ^ 5 = 1 ∧ ((-1 : ℂ) / z) ^ 5 = 1 := by
  obtain ⟨_,z,hz,hr,hc,_⟩ :=
    (printedUnitGainNormalization standardFourierSquare standardFourierSquare
      (Equiv.refl Axis) (Equiv.refl Axis) literalFourier_BH literalFourier_BH).1
      (fun _ => -1) (fun _ => -1) minusOne_unit minusOne_unit minusOne_pair
  have hprod :=
    (original_gain_common_scalar standardFourierSquare standardFourierSquare
      (Equiv.refl Axis) (Equiv.refl Axis) literalFourier_BH.1 literalFourier_BH.1
      (fun _ => -1) (fun _ => -1) minusOne_pair).1
  exact ⟨literalFourier_BH,minusOne_unit,minusOne_pair,minusOne_not_fifth,hprod,
    z,hz,hr (0,0),hc (0,0)⟩

/-- The mutation's new pre-normalized assertion fails on the actual
Fourier board, independently of the conformance proof. -/
theorem pre_normalized_original_gains_refuted :
    ¬ (∀ (H K : Square) (r c : Equiv.Perm Axis), butson H → butson K →
      ∀ a b : Axis → ℂ, unitGain a → unitGain b →
        (∀ i j, K i j = H (r i) (c j) * a i * b j) →
        (∀ i, a i ^ 5 = 1) ∧ (∀ j, b j ^ 5 = 1)) := by
  intro h
  have bad := h standardFourierSquare standardFourierSquare
    (Equiv.refl Axis) (Equiv.refl Axis) literalFourier_BH literalFourier_BH
    (fun _ => -1) (fun _ => -1) minusOne_unit minusOne_unit minusOne_pair
  exact minusOne_not_fifth (bad.1 (0,0))

end LegendrePairs.Order25.FifthCensus
end
