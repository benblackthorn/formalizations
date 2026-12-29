module

public import BHP3FrameSelect

import Mathlib.LinearAlgebra.Matrix.ToLin

public section

/- The scalar and triple blocks in the simultaneous basis.
v is the INVERSE of the requested physical exponent u. -/
namespace BHP3Rect.Paired
open Gauss Spectrum Transport BHP3Minor.Lift

/-- Character value with the exponent multiplied by the selected power of two. -/
@[expose] noncomputable def turnValue (χ : Phase ℂ) (v : F) (k : Fin 4) : ℂ :=
  χ.val (2^k.val * v)

/-- Scalar eigenvalues for the central line and the remaining one-dimensional factors. -/
@[expose] noncomputable def soloVal (χ : Phase ℂ) (v : F) : Solo → ℂ
  | .inl _ => -1
  | .inr (k,_) => (turnValue χ v k)^3

/-- Three-dimensional Fourier block with normalization `5b` at the selected phase. -/
@[expose] noncomputable def tripleMat (χ : Phase ℂ) (b : ℂ) (v : F) (w : Wave) : Raw ℂ :=
  (5*b) • triple (kind w.2) (turnValue χ v w.1)

/-- Apply the scalar and three-dimensional blocks independently in common coordinates. -/
@[expose] noncomputable def shuffle (χ : Phase ℂ) (b : ℂ) (v : F) (x : Vec) : Vec
  | .inl i => soloVal χ v i * x (.inl i)
  | .inr (w,i) => (tripleMat χ b v w).mulVec (colAt x w) i

/-- Linear form of the block action for the exponent parameter `v`. -/
@[expose] noncomputable def letter (χ : Phase ℂ) (b : ℂ) (v : F) : Vec →ₗ[ℂ] Vec where
  toFun := shuffle χ b v
  map_add' x y := by
    funext k
    rcases k with (i|⟨w,i⟩)
    · exact mul_add _ _ _
    · exact congrFun (Matrix.mulVec_add (tripleMat χ b v w) (colAt x w) (colAt y w)) i
  map_smul' c x := by
    funext k
    rcases k with (i|⟨w,i⟩)
    · exact mul_left_comm (soloVal χ v i) c (x (.inl i))
    · exact congrFun (Matrix.mulVec_smul (tripleMat χ b v w) c (colAt x w)) i

theorem cell_switch (χ : Phase ℂ) (b : ℂ) (v : F) (x : Vec) (w : Wave) :
    cellAt (letter χ b v x) w =
      switchCell (kind w.2) b (turnValue χ v w.1) (cellAt x w) := by
  funext j
  rcases j with (a|i)
  · rcases w with ⟨k,p|q⟩
    · change (0 : ℂ) = 1 * 0
      rw [mul_zero]
    · rfl
  · rfl

variable {χ : Phase ℂ} {b : ℂ} {u v : F}

theorem piece_action (hn : χ.val 1 ≠ 1) (hb : 10*b = 1) (hu : u*v = 1)
    (x : Vec) (t : Tag) :
    (literal χ b u).mulVec (piece χ t x) = piece χ t (letter χ b v x) := by
  rcases t with (a|w)
  · change (literal χ b u).mulVec (zeroSeed χ (x (.inl (.inl ())))) =
      zeroSeed χ ((-1) * x (.inl (.inl ())))
    rw [zero_action hn hb hu, neg_one_mul]
  · let n := w.1.val
    have sc : (2:F)^n * (3^n*u) = u := by
      rw [← mul_assoc, inverse_power, one_mul]
    have uv : (3^n*u) * ((2:F)^n*v) = 1 := by
      rw [show (3^n*u) * ((2:F)^n*v) = (2^n*3^n) * (u*v) by ring1,
        inverse_power, hu, one_mul]
    have tw : Twists (travel w) (2^n) := travel_twist w
    rw [piece, piece, cell_switch]
    have h := tw.letter χ b (3^n*u) (localSeed χ (kind w.2) (cellAt x w))
    rw [sc, seed_action hn hb uv] at h
    exact h.symm

theorem combine_action (hn : χ.val 1 ≠ 1) (hb : 10*b = 1) (hu : u*v = 1)
    (x : Vec) :
    (literal χ b u).mulVec (combine χ x) = combine χ (letter χ b v x) := by
  change Matrix.toLin' (literal χ b u) (∑ t : Tag, piece χ t x) =
    ∑ t : Tag, piece χ t (letter χ b v x)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun t _ => piece_action hn hb hu x t)

end BHP3Rect.Paired
