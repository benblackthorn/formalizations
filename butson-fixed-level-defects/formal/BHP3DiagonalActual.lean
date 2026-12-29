module

public import BHP3DiagonalDirect
public import Mathlib.Data.Matrix.Basic

public section

/- The basis is unchanged under powering. The rows are actual Site;
the column index Pack is a different type, with the Fourier bit first. -/
namespace BHP3Rect.Spectrum.Listed
open BHP3CRT.Cubic BHP3CRT.Cubic.Quintic BHP3CRT.Rotations

theorem raise_columns {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A : Matrix I I ℂ} {μ : J → ℂ}
    {E : Matrix I J ℂ} (he : A * E = E * Matrix.diagonal μ) (n : ℕ) :
    A^n * E = E * Matrix.diagonal (fun i => (μ i)^n) := by
  have hp : A^n * E = E * (Matrix.diagonal μ)^n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, he, ← Matrix.mul_assoc,
        ih, Matrix.mul_assoc]
  rw [Matrix.diagonal_pow] at hp
  exact hp

theorem Display.raised {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A : Matrix I I ℂ} {μ : J → ℂ}
    (h : Display A μ) (n : ℕ) : Display (A^n) (fun i => (μ i)^n) := by
  obtain ⟨E,D,hed,hde,he⟩ := h
  exact ⟨E,D,hed,hde,raise_columns he n⟩

variable {ζ : ℂ} {R S : Label → ℂ}

theorem actual_display (hζ : IsPrimitiveRoot ζ 5) (hR : tripleAt ζ R)
    (hS : tripleAt (ζ^2) S) (law : RelationLaw R S) :
    Display (literal (Integral.powers ζ hζ.pow_eq_one) (10 : ℂ)⁻¹ 1)
      (fun j : Pack => value ζ (rowOf R) (rowOf S) (addressOf j)) :=
  direct_display hζ (of_triple hR) (of_triple hS)
    (labels hζ (of_triple hR) (of_triple hS) law)

theorem actual_ten (hζ : IsPrimitiveRoot ζ 5) (hR : tripleAt ζ R)
    (hS : tripleAt (ζ^2) S) (law : RelationLaw R S) :
    Display ((literal (Integral.powers ζ hζ.pow_eq_one) (10 : ℂ)⁻¹ 1)^10)
      (fun j : Pack => lamp R S (project (addressOf j))) := by
  have h := (actual_display hζ hR hS law).raised 10
  simpa only [at_ten hζ R S] using h

end BHP3Rect.Spectrum.Listed
