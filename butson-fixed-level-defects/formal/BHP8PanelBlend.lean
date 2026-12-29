module

public import BHP8FrameLinear
public import BHP8RoutedAxes
public import BHP8PanelRead
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

public section

/- The chart sends three standard axes to a real basis. Its expansion
   is used before complex scalar extension. The first coordinate of
   TripleIndex is the copy, the second the Cartesian direction. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Panel

open Butson.EightMoment.Rotation (Mat block Triple)
open Butson.EightMoment.Rotation.Circles (Frame atom Point e f j)

variable {R : Mat Cell} {c t : ℝ}

/-- Cartesian basis vector corresponding to the selected rotation coordinate. -/
@[expose] def axis (i : Fin 3) : Point := if i = 0 then e else if i = 1 then f else j

/-- Coordinate of a real three-vector along the selected axis. -/
@[expose] def coord (x : Point) (i : Fin 3) : ℝ :=
  if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2

private theorem scale3 (z : block R) (a b d x y w : ℝ) :
    (a : ℂ) • ((x : ℂ) • z) + (b : ℂ) • ((y : ℂ) • z) + (d : ℂ) • ((w : ℂ) • z) =
      ((a*x + b*y + d*w : ℝ) : ℂ) • z := by
  simp only [Complex.ofReal_add, Complex.ofReal_mul, add_smul, mul_smul]

theorem spread (s : Frame c t) (z : block R) (x : Point) :
    (∑ k : Fin 3, (coord x k : ℂ) • atom z (s.xyz (axis k))) = atom z (s.xyz x) := by
  rw [Fin.sum_univ_three, s.expansion x]
  apply Prod.ext
  · exact scale3 z x.1 x.2.1 x.2.2 (s.xyz e).1 (s.xyz f).1 (s.xyz j).1
  exact Prod.ext
    (scale3 z x.1 x.2.1 x.2.2 (s.xyz e).2.1 (s.xyz f).2.1 (s.xyz j).2.1)
    (scale3 z x.1 x.2.1 x.2.2 (s.xyz e).2.2 (s.xyz f).2.2 (s.xyz j).2.2)

/-- Tensor a vector from the axis space with a fixed real three-vector. -/
private def atomMap (R : Mat Cell) (x : Point) : block R →ₗ[ℂ] Triple R where
  toFun z := atom z x
  map_add' u v := by
    exact Prod.ext (smul_add (x.1 : ℂ) u v)
      (Prod.ext (smul_add (x.2.1 : ℂ) u v) (smul_add (x.2.2 : ℂ) u v))
  map_smul' a v := by
    exact Prod.ext (smul_comm (x.1 : ℂ) a v)
      (Prod.ext (smul_comm (x.2.1 : ℂ) a v) (smul_comm (x.2.2 : ℂ) a v))

/-- Choice of basis for the three-dimensional range of the axis projection. -/
abbrev Poles (R : Mat Cell) := Module.Basis (Fin 3) ℂ (block R)

variable (s : Frame c t) (b : Poles R)

/-- Combine the three copies of the rotation basis using the chosen frame and axis basis. -/
@[expose] def blend : Lane →ₗ[ℂ] Triple R where
  toFun x := ∑ i : TripleIndex, x i • atom (b i.1) (s.xyz (axis i.2))
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    change (∑ i : TripleIndex, (a * x i) • atom (b i.1) (s.xyz (axis i.2))) =
      a • (∑ i : TripleIndex, x i • atom (b i.1) (s.xyz (axis i.2)))
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, mul_smul, smul_add]

theorem blend_single (l : TripleIndex) :
    blend s b (Pi.single l 1) = atom (b l.1) (s.xyz (axis l.2)) := by
  change (∑ i : TripleIndex, (Pi.single l (1 : ℂ) : Lane) i •
    atom (b i.1) (s.xyz (axis i.2))) = _
  rw [Finset.sum_eq_single l]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

/-- Coefficients of a simple tensor in the axis basis and Cartesian frame. -/
def pack (v : block R) (x : Point) : Lane :=
  fun i => b.repr v i.1 * (coord (s.xyz.symm x) i.2 : ℂ)

theorem blend_pack (v : block R) (x : Point) :
    blend s b (pack s b v x) = atom v x := by
  change (∑ i : TripleIndex, pack s b v x i • atom (b i.1) (s.xyz (axis i.2))) = _
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : Fin 3, b.repr v i • atomMap R x (b i) := by
      apply Finset.sum_congr rfl
      intro i _
      change (∑ k : Fin 3, (b.repr v i * (coord (s.xyz.symm x) k : ℂ)) •
        atom (b i) (s.xyz (axis k))) = b.repr v i • atom (b i) x
      have h := spread s (b i) (s.xyz.symm x)
      rw [s.xyz.apply_symm_apply] at h
      rw [← h]
      simp only [Fin.sum_univ_three, mul_smul, smul_add]
    _ = atom v x := by
      have h := congrArg (fun y => atomMap R x y) (b.sum_repr v)
      simp only [map_sum, map_smul] at h
      exact h

end Butson.EightMoment.PeakBridge.Panel
end
