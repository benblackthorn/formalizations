module

public import BHP8PeakBlocks
public import Mathlib.Data.Matrix.Mul

import Mathlib.LinearAlgebra.Matrix.ConjTranspose

public section

/- All three summands are fixed by the same orthogonal partition.
   No global action, angle, trace or dimension comparison is assumed. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Joint

open Butson.EightMoment.Rotation (Mat Input U)

variable {K L M R W J R₂ W₂ J₂ : Mat Cell}

private theorem reverse_zero {X Y : Mat Cell} (xs : X.conjTranspose = X)
    (ys : Y.conjTranspose = Y) (h : X * Y = 0) : Y * X = 0 := by
  have a := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, xs, ys, Matrix.conjTranspose_zero] at a
  exact a

private theorem frame_left (a : SplitFrame K) : K * a.embed = a.embed := by
  calc
    _ = a.embed * a.read * a.embed :=
      congrArg (fun X : Mat Cell => X * a.embed) a.project.symm
    _ = _ := by rw [Matrix.mul_assoc, a.inverse, Matrix.mul_one]

private theorem frame_right (a : SplitFrame K) : a.read * K = a.read := by
  calc
    _ = a.read * (a.embed * a.read) :=
      congrArg (fun X : Mat Cell => a.read * X) a.project.symm
    _ = _ := by rw [← Matrix.mul_assoc, a.inverse, Matrix.one_mul]

private theorem out_zero (a : SplitFrame K) (e : M * K = 0) :
    M * a.embed = 0 := by
  calc
    _ = M * (K * a.embed) := by rw [frame_left]
    _ = 0 := by rw [← Matrix.mul_assoc, e, Matrix.zero_mul]

private theorem in_zero (a : SplitFrame K) (e : K * M = 0) :
    a.read * M = 0 := by
  calc
    _ = a.read * K * M := by rw [frame_right]
    _ = 0 := by rw [Matrix.mul_assoc, e, Matrix.mul_zero]

private theorem cross_zero (a : SplitFrame K) (b : SplitFrame L) (e : K * L = 0) :
    a.read * b.embed = 0 := by
  calc
    _ = a.read * (L * b.embed) := by rw [frame_left]
    _ = 0 := by rw [← Matrix.mul_assoc, in_zero a e, Matrix.zero_mul]

/-- Combine the two rotation actions and the indicated finite power on their complement. -/
@[expose] def glue (a : SplitFrame K) (b : SplitFrame L) (M : Mat Cell)
    (X Y : Mat TripleIndex) (k : Fin 4) : Mat Cell :=
  a.embed * X * a.read + b.embed * Y * b.read + U^k.val * M

variable (d : Input K L M R W J R₂ W₂ J₂) (a : SplitFrame K) (b : SplitFrame L)

include d in
theorem glue_first (X Y : Mat TripleIndex) (k : Fin 4) :
    glue a b M X Y k * a.embed = a.embed * X := by
  have lk := reverse_zero d.part.fst.self d.part.snd.self d.part.kl
  have mk := reverse_zero d.part.fst.self d.part.fin.self d.part.km
  simp only [glue, Matrix.add_mul, Matrix.mul_assoc, a.inverse, cross_zero b a lk,
    out_zero a mk, Matrix.mul_zero, Matrix.mul_one, add_zero]

include d in
theorem glue_second (X Y : Mat TripleIndex) (k : Fin 4) :
    glue a b M X Y k * b.embed = b.embed * Y := by
  have ml := reverse_zero d.part.snd.self d.part.fin.self d.part.lm
  simp only [glue, Matrix.add_mul, Matrix.mul_assoc, b.inverse, cross_zero a b d.part.kl,
    out_zero b ml, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]

include d in
theorem glue_last (X Y : Mat TripleIndex) (k : Fin 4) :
    glue a b M X Y k * M = U^k.val * M := by
  simp only [glue, Matrix.add_mul, Matrix.mul_assoc, in_zero a d.part.km, in_zero b d.part.lm,
    d.part.fin.idem, Matrix.mul_zero, zero_add]

private theorem recover (a : SplitFrame K) {X Y : Mat Cell}
    (ha : X * a.embed = Y * a.embed) : X * K = Y * K := by
  calc
    _ = X * (a.embed * a.read) :=
      congrArg (fun Z : Mat Cell => X * Z) a.project.symm
    _ = Y * (a.embed * a.read) := by rw [← Matrix.mul_assoc, ha, Matrix.mul_assoc]
    _ = _ := congrArg (fun Z : Mat Cell => Y * Z) a.project

include d in
theorem on_blocks {X Y : Mat Cell} (ha : X * a.embed = Y * a.embed)
    (hb : X * b.embed = Y * b.embed) (hm : X * M = Y * M) : X = Y := by
  calc
    _ = X * (K + L + M) := by rw [d.part.cover, Matrix.mul_one]
    _ = Y * (K + L + M) := by
      simp only [Matrix.mul_add, recover a ha, recover b hb, hm]
    _ = Y := by rw [d.part.cover, Matrix.mul_one]

end Butson.EightMoment.PeakBridge.Joint
end
