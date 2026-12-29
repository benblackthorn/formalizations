module

public import BHMainPlantCharacters

public import BHT11ClockLane

public import BHT11LevelsStatement

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace BHT11Direct
open BHT11Levels (Axis)
open scoped ComplexConjugate

variable {q p r : ℕ} {ζ η : ℂ}

export Butson.PrimeClock (Word)

/-- Prime-residue dot product of two Fourier words. -/
@[expose] def dot (c x : Word p r) : ZMod p := ∑ t, c t * x t

/-- Indicator of residue zero, valued in the base ring. -/
@[expose] def hit (s : ZMod q) : ZMod q := if s = 0 then 1 else 0
/-- Indicator of the single exceptional pair of outer residues. -/
@[expose] def spike (s k : ZMod q) : ZMod q := if s = 0 then hit k else 0

/-- Crossed bilinear exponent with one unit added at the exceptional pair. -/
@[expose] def digit (s z k y : ZMod q) : ZMod q := z*k + s*y + spike s k

export BHMain.Plant.Fourier (phase)

/-- Level matrix with a single exceptional outer phase and an elementary abelian Fourier factor. -/
@[expose] def H (q p r : ℕ) (ζ η : ℂ) : Matrix (Axis q p r) (Axis q p r) ℂ :=
  Matrix.of fun i j =>
    phase ζ (digit i.1.1 i.1.2 j.1.1 j.1.2) * phase η (dot i.2 j.2)

/-- Translation size `b/u` in the base residue ring. -/
@[expose] def jump (b u : (ZMod q)ˣ) : ZMod q := (b : ZMod q) * (↑(u⁻¹) : ZMod q)

/-- Twisted alternating sum of the exceptional indicators around one transport rectangle. -/
@[expose] def edge (a b u : (ZMod q)ˣ) (s k : ZMod q) : ZMod q :=
  (u : ZMod q) *
    ((spike s (k+jump a u) - spike (s+jump b u) (k+jump a u)) -
      (spike s k - spike (s+jump b u) k))

/-- Subtract the inverse-twist multiple of a clock frequency from a row word. -/
@[expose] def second (ρ : ZMod q →+* ZMod p) (u : (ZMod q)ˣ) (h d : Word p r) : Word p r :=
  fun t => h t - ρ (↑(u⁻¹) : ZMod q) * d t

/-- The gauge is fixed before u is selected. -/
@[expose] def gauge (ρ : ZMod q →+* ZMod p) (b : (ZMod q)ˣ) (c d : Word p r)
    (s : ZMod q) : ZMod p :=
  ρ ((↑(b⁻¹) : ZMod q) * s) * dot c d

theorem dot_second (ρ : ZMod q →+* ZMod p) (u : (ZMod q)ˣ)
    (c d h : Word p r) :
    dot c (second ρ u h d) = dot c h - ρ (↑(u⁻¹) : ZMod q) * dot c d := by
  simp only [dot, second, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

theorem gauge_step (ρ : ZMod q →+* ZMod p) (b u : (ZMod q)ˣ)
    (c d : Word p r) (s : ZMod q) :
    gauge ρ b c d (s+jump b u) =
      gauge ρ b c d s + ρ (↑(u⁻¹) : ZMod q) * dot c d := by
  have cancel : (↑(b⁻¹) : ZMod q) * (b : ZMod q) = 1 := by simp
  unfold gauge jump
  rw [mul_add, ← mul_assoc (↑(b⁻¹) : ZMod q) (b : ZMod q), cancel,
    one_mul, map_add, add_mul]

/-- Twisted difference of the two base exponents at one column. -/
@[expose] def base (u : (ZMod q)ˣ) (s z s' z' k y : ZMod q) : ZMod q :=
  (u : ZMod q) * digit s z k y - (u : ZMod q) * digit s' z' k y

end BHT11Direct
