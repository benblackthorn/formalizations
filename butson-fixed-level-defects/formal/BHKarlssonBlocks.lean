module

public import BHKarlssonCell

import BHKarlssonGram

public section

noncomputable section

namespace BHKarlsson

open BHT11Amplify (hadamard)
open scoped Matrix ComplexConjugate

/-- Central entries, two horizontal phases and two vertical phases. -/
structure Parameters where
  /-- First central entry of the first inner block. -/
  a : ℂ
  /-- Second central entry of the first inner block. -/
  b : ℂ
  /-- Horizontal phase in the middle block column. -/
  x : ℂ
  /-- Horizontal phase in the last block column. -/
  u : ℂ
  /-- Vertical phase in the middle block row. -/
  y : ℂ
  /-- Vertical phase in the last block row. -/
  v : ℂ

/-- The two norm equations and four phase matches in the inner square. -/
structure Valid (p : Parameters) : Prop where
  a : Balanced p.a p.b
  b : Balanced (-1-p.a) (-1-p.b)
  x : Phase p.x
  u : Phase p.u
  y : Phase p.y
  v : Phase p.v
  xy : Compatible p.a p.b p.x p.y
  uy : Compatible (-1-p.a) (-1-p.b) p.u p.y
  xv : Compatible (-1-p.a) (-1-p.b) p.x p.v
  uv : Compatible p.a p.b p.u p.v

/-- The block array before returning to the original labels. -/
@[expose] def blocks (p : Parameters) (i j : Fin 3) : Small :=
  let A := core p.a p.b
  let B := core (-1-p.a) (-1-p.b)
  ![![top 1, top p.x, top p.u],
    ![side p.y, cell A p.x p.y, cell B p.u p.y],
    ![side p.v, cell B p.x p.v, cell A p.u p.v]] i j

/-- Index a row of the chart in the original matrix. -/
@[expose] def rowIndex (c : Bool) : Fin 3 × Fin 2 ≃ Fin 6 where
  toFun p := rowOrder c (slot p.1 p.2)
  invFun := if c then ![(0,0),(0,1),(1,0),(2,0),(1,1),(2,1)]
    else ![(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)]
  left_inv := by cases c <;> unfold Function.LeftInverse <;> decide +kernel
  right_inv := by cases c <;> unfold Function.RightInverse Function.LeftInverse <;> decide +kernel

/-- Index a column of the chart in the original matrix. -/
@[expose] def colIndex (c : Bool) : Fin 3 × Fin 2 ≃ Fin 6 where
  toFun p := colOrder c (slot p.1 p.2)
  invFun := if c then ![(0,0),(1,0),(2,0),(0,1),(1,1),(2,1)]
    else ![(0,0),(1,0),(2,0),(1,1),(0,1),(2,1)]
  left_inv := by cases c <;> unfold Function.LeftInverse <;> decide +kernel
  right_inv := by cases c <;> unfold Function.RightInverse Function.LeftInverse <;> decide +kernel

/-- Return the constructed blocks to the original labelled coordinates. -/
@[expose] def assemble (c : Bool) (p : Parameters) : Seed := fun i j =>
  let r := (rowIndex c).symm i
  let s := (colIndex c).symm j
  blocks p r.1 s.1 r.2 s.2

theorem assemble_entry (c : Bool) (p : Parameters) (r s : Fin 3 × Fin 2) :
    assemble c p (rowIndex c r) (colIndex c s) = blocks p r.1 s.1 r.2 s.2 := by
  simp [assemble]

theorem tile_assemble (c : Bool) (p : Parameters) (u v : Fin 3) :
    tile c (assemble c p) u v = blocks p u v :=
  Matrix.ext fun i j => assemble_entry c p (u,i) (v,j)

theorem coreA_assemble (c : Bool) (p : Parameters) (hx : Phase p.x) (hy : Phase p.y) :
    coreA c (assemble c p) = core p.a p.b := by
  unfold coreA
  simp only [tile_assemble]
  exact recover_core _ hx hy

theorem block_hadamard {p : Parameters} (hp : Valid p) (i j : Fin 3) :
    hadamard (blocks p i j) := by
  have one : Phase 1 := by simp [Phase]
  fin_cases i <;> fin_cases j
  · exact gram_hadamard (top_gram one) (top_flat one)
  · exact gram_hadamard (top_gram hp.x) (top_flat hp.x)
  · exact gram_hadamard (top_gram hp.u) (top_flat hp.u)
  · exact gram_hadamard (side_gram hp.y) (side_flat hp.y)
  · exact gram_hadamard (cell_gram (core_gram hp.a) hp.x hp.y) (cell_flat hp.a hp.x hp.y hp.xy)
  · exact gram_hadamard (cell_gram (core_gram hp.b) hp.u hp.y) (cell_flat hp.b hp.u hp.y hp.uy)
  · exact gram_hadamard (side_gram hp.v) (side_flat hp.v)
  · exact gram_hadamard (cell_gram (core_gram hp.b) hp.x hp.v) (cell_flat hp.b hp.x hp.v hp.xv)
  · exact gram_hadamard (cell_gram (core_gram hp.a) hp.u hp.v) (cell_flat hp.a hp.u hp.v hp.uv)

end BHKarlsson
end
