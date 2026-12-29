module

public import BHP3FullBoard
public import BHP3CenterActual
public import Mathlib.LinearAlgebra.Matrix.ToLin

public section

/- Coordinate equations for the same 100-vector basis, for every
physical exponent u and its inverse v. -/
namespace BHP3Rect.Full
open Gauss Spectrum.Listed Paired

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

/-- Linear action of a twisted Berezin matrix on phase arrays. -/
@[expose] noncomputable def op (u : F) : Tape ℂ →ₗ[ℂ] Tape ℂ :=
  Matrix.toLin' (original ζ hζ u)

/-- Representation with identity on the gauge and the specified centered action. -/
@[expose] noncomputable def chart (v : F) : Screen →ₗ[ℂ] Screen :=
  board 1 (letter (phase ζ hζ) (10 : ℂ)⁻¹ v)

theorem onFrame {u v : F} (hu : u*v = 1) (x : Screen) :
    op ζ hζ u (fullFrame ζ hζ x) = fullFrame ζ hζ (chart ζ hζ v x) := by
  have hn : u ≠ 0 := by
    intro h
    rw [h,zero_mul] at hu
    exact (by decide : (0 : F) ≠ 1) hu
  have hm : (original ζ hζ u).mulVec (veil (high x)) = veil (high x) :=
    fixed_unit ζ hζ hn (fun i => high x (.inl i)) (tail (high x))
  change (original ζ hζ u).mulVec (fullFrame ζ hζ x) =
    fullFrame ζ hζ (board 1 (letter (phase ζ hζ) (10 : ℂ)⁻¹ v) x)
  rw [fullFrame_apply,fullFrame_apply,board_high,board_low,Matrix.one_mulVec,
    Matrix.mulVec_add,hm]
  exact congrArg (fun y : Tape ℂ => veil (high x) + y) (aligned_action ζ hζ hu (low x))

theorem base_dimension :
    Module.finrank ℂ (endSpace (op ζ hζ 1)) = 618 := by
  have e := linComm (original ζ hζ 1)
  exact e.finrank_eq.symm.trans (literal_dimension ζ hζ)

theorem chart_dimension :
    Module.finrank ℂ (endSpace (chart ζ hζ 1)) = 618 := by
  have e := carryEnd (fullFrame ζ hζ) (onFrame ζ hζ (one_mul (1 : F)))
  exact e.finrank_eq.trans (base_dimension ζ hζ)

end BHP3Rect.Full
