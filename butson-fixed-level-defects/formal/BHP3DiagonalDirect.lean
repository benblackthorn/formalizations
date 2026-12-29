module

public import BHP3DiagonalLocal
public import Mathlib.Data.Matrix.Block

public section

/- Independent local choices are legitimate: each operates on exactly
one Fourier block. The final basis is back in the original Site rows. -/
namespace BHP3Rect.Spectrum.Listed

theorem past_blocks {M : Plane → Matrix Bits Bits ℂ} {v : Plane → Bits → ℂ}
    (h : ∀ ν, Display (M ν) (v ν)) :
    Display (Matrix.blockDiagonal M) (fun j : Pack => v j.2 j.1) := by
  let E := fun ν => Classical.choose (h ν)
  let D := fun ν => Classical.choose (Classical.choose_spec (h ν))
  have ok (ν : Plane) : E ν * D ν = 1 ∧ D ν * E ν = 1 ∧
      M ν * E ν = E ν * Matrix.diagonal (v ν) :=
    Classical.choose_spec (Classical.choose_spec (h ν))
  refine ⟨Matrix.blockDiagonal E, Matrix.blockDiagonal D, ?_, ?_, ?_⟩
  · have he : (fun ν => E ν * D ν) = (1 : Plane → Matrix Bits Bits ℂ) :=
      funext fun ν => (ok ν).1
    rw [← Matrix.blockDiagonal_mul, he, Matrix.blockDiagonal_one]
  · have hd : (fun ν => D ν * E ν) = (1 : Plane → Matrix Bits Bits ℂ) :=
      funext fun ν => (ok ν).2.1
    rw [← Matrix.blockDiagonal_mul, hd, Matrix.blockDiagonal_one]
  · have hm : (fun ν => M ν * E ν) = (fun ν => E ν * Matrix.diagonal (v ν)) :=
      funext fun ν => (ok ν).2.2
    rw [← Matrix.blockDiagonal_mul, hm,
      Matrix.blockDiagonal_mul E (fun ν => Matrix.diagonal (v ν)), Matrix.blockDiagonal_diagonal]

/-- Spectral label of a position in the Fourier basis. -/
@[expose] noncomputable def addressOf (j : Pack) : Point := panel j.2 j.1

theorem direct_display {z : ℂ} (hz : IsPrimitiveRoot z 5) {r w : Fin 3 → ℂ}
    (hr : Generic z r) (hw : Generic (z^2) w) (hi : Function.Injective (value z r w)) :
    Display (literal (Integral.powers z hz.pow_eq_one) (10 : ℂ)⁻¹ 1)
      (fun j => value z r w (addressOf j)) := by
  obtain ⟨hn,hd,_⟩ := guards hz
  let χ := Integral.powers z hz.pow_eq_one
  let b := (10 : ℂ)⁻¹
  obtain ⟨E,D,hED,hDE,hE⟩ := past_blocks (M := block χ b 1)
    (v := fun ν i => value z r w (panel ν i)) (panel_display hz hr hw hi)
  refine ⟨synth χ * E, D * read χ b, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc E D, hED, Matrix.one_mul, synth_read hn hd]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (read χ b) (synth χ),
      read_synth hn hd, Matrix.one_mul, hDE]
  · change literal χ b 1 * (synth χ * E) =
      (synth χ * E) * Matrix.diagonal (fun j : Pack => value z r w (panel j.2 j.1))
    rw [← Matrix.mul_assoc, diagonalizes, Matrix.mul_assoc, hE,
      Matrix.mul_assoc (synth χ) E]

end BHP3Rect.Spectrum.Listed
