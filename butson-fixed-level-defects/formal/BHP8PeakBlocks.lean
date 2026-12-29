module

public import BHP8CycleTrace
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

public section

/- The two nine-dimensional pieces are three copies of each rotation.
   The second sign is a function of k, not an independent component. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open Butson.EightMoment.Rotation (Input Mat U finite_trace)

/-- A copy index and a Cartesian axis within that copy. -/
abbrev TripleIndex := Fin 3 × Fin 3

/-- Embedding and coordinate map identifying a projected block with three triples. -/
structure SplitFrame (K : Mat Cell) where
  /-- Insert three triples of complex coordinates into the seed phase space. -/
  embed : Matrix Cell TripleIndex ℂ
  /-- Recover the coordinates after projection to the block. -/
  read : Matrix TripleIndex Cell ℂ
  /-- Reading and then embedding acts as the prescribed projection. -/
  project : embed * read = K
  /-- Reading an embedded coordinate vector recovers it exactly. -/
  inverse : read * embed = 1

/-- Three diagonal copies of the same real matrix scaled by a common scalar. -/
@[expose] def copies (s : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : Mat TripleIndex :=
  Matrix.of fun i j => if i.1 = j.1 then ((s * A i.2 j.2 : ℝ) : ℂ) else 0

theorem copies_trace (s : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (copies s A).trace = ((3 * s * A.trace : ℝ) : ℂ) := by
  change (∑ i : TripleIndex, copies s A i i) =
    ((3 * s * (∑ i : Fin 3, A i i) : ℝ) : ℂ)
  rw [Fintype.sum_prod_type]
  simp [copies, Fin.sum_univ_three]; ring

theorem read_block {K : Mat Cell} (f : SplitFrame K) (Z : Mat Cell)
    (s : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (u : Z * f.embed = f.embed * copies s A) :
    (Z * K).trace = ((3 * s * A.trace : ℝ) : ℂ) := by
  calc
    _ = (Z * (f.embed * f.read)).trace := by rw [f.project]
    _ = ((f.embed * copies s A) * f.read).trace := by
      rw [← Matrix.mul_assoc,u]
    _ = (f.read * (f.embed * copies s A)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by rw [← Matrix.mul_assoc, f.inverse, Matrix.one_mul, copies_trace]

/-- Alternating sign of the cyclic label on the second rotation block. -/
@[expose] def parity (k : Fin 4) : ℝ := if k = 0 ∨ k = 2 then 1 else -1

/-- Trace of the order-four action on the complementary eighteen-space. -/
@[expose] def residual (k : Fin 4) : ℝ := if k = 0 then 18 else 10

/-- Fix the first axis and use complex multiplication in the other two coordinates. -/
@[expose] def turn (z : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 1 else 0) else
    if j = 0 then 0 else if i = j then z.re else if i = 1 then -z.im else z.im

/-- Fourth root of unity for the specified power of a quarter-turn. -/
@[expose] def quarter (k : Fin 4) : ℂ :=
  if k = 0 then 1 else if k = 1 then Complex.I else if k = 2 then -1 else -Complex.I

theorem turn_trace (z : ℂ) : (turn z).trace = 1 + 2*z.re := by
  change (∑ i : Fin 3, turn z i i) = _
  simp [turn, Fin.sum_univ_three]; ring

variable {K L M R W J R₂ W₂ J₂ : Mat Cell}

theorem read_three (d : Input K L M R W J R₂ W₂ J₂)
    (a : SplitFrame K) (b : SplitFrame L) (Z : Mat Cell)
    (A D : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 4)
    (u : Z * a.embed = a.embed * copies 1 A)
    (v : Z * b.embed = b.embed * copies (parity k) D)
    (w : Z * M = U ^ k.val * M) :
    Z.trace = ((3*A.trace + 3*parity k*D.trace + residual k : ℝ) : ℂ) := by
  have e : Z = Z * K + Z * L + Z * M := by
    rw [← Matrix.mul_add, ← Matrix.mul_add, d.part.cover, Matrix.mul_one]
  have last : (Z * M).trace = (residual k : ℂ) := by
    rw [finite_trace d Z k w]
    unfold residual
    split <;> norm_num
  calc
    _ = (Z * K + Z * L + Z * M).trace := congrArg Matrix.trace e
    _ = _ := by
      rw [Matrix.trace_add, Matrix.trace_add, read_block a Z 1 A u,
        read_block b Z (parity k) D v, last]
      push_cast; ring

end Butson.EightMoment.PeakBridge
end
