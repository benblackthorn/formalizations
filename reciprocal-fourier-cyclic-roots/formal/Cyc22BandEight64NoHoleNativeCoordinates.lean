module

public import Cyc22BandEight64NoHoleNativeListing

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

open scoped BigOperators
open AdjFold.Twelve
local notation "keyResidue" => AdjFold.Twelve.residue
open AdjFold.Twelve.DoubleIndex (fork)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

/-- Raw orders only. All four lists are on the original labelled layers.
The orientation is fixed by the first dyad member, not by a choice of root. -/
structure Orders (U V : Shore) (a : Fin 2) where
  /-- Ordering of the six major row residues. -/
  X : Fin 6 ≃ ↥(keys U a)
  /-- Ordering of the two minor row residues. -/
  Y : Fin 2 ≃ ↥(keys U (opp a))
  /-- Ordering of the four even column residues. -/
  P : Fin 4 ≃ ↥(keys V 0)
  /-- Ordering of the four odd column residues. -/
  N : Fin 4 ≃ ↥(keys V (opp 0))

variable {U V : Shore} {a : Fin 2}

namespace Orders

/-- Combined ordering of the six major and two minor row sites. -/
@[expose] def rows (L : Orders U V a) : Fin 8 ≃ ↥U := joined U a L.X L.Y

/-- Combined ordering of the two groups of four column sites. -/
@[expose] def cols (L : Orders U V a) : Fin 8 ≃ ↥V := joined V 0 L.P L.N

/-- Midpoint of the two ordered minor residues. -/
@[expose] def mid (L : Orders U V a) : K := ((L.Y 0).val + (L.Y 1).val) / 2

/-- Signed half-difference of the two ordered minor residues. -/
@[expose] def step (L : Orders U V a) : K := ((L.Y 0).val - (L.Y 1).val) / 2

/-- Mean of the four even column residues. -/
@[expose] def center (L : Orders U V a) : K := (∑ i, (L.P i).val) / 4

/-- Row displacement from the midpoint divided by the signed half-gap. -/
@[expose] def x (L : Orders U V a) (i : Fin 8) : K :=
  (keyResidue (L.rows i).val - L.mid) / L.step

/-- Column displacement from the even mean multiplied by the signed half-gap. -/
@[expose] def w (L : Orders U V a) (j : Fin 8) : K :=
  L.step * (keyResidue (L.cols j).val - L.center)

theorem step_ne (L : Orders U V a) : L.step ≠ 0 := by
  have ne : (L.Y 0).val ≠ (L.Y 1).val := fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (L.Y.injective (Subtype.ext h))
  exact div_ne_zero (sub_ne_zero.mpr ne) (by decide : (2 : K) ≠ 0)

theorem row_tag (L : Orders U V a) (i : Fin 8) :
    parity (L.rows i).val = if i.val < 6 then a else opp a :=
  joined_tags U a L.X L.Y i

theorem col_tag (L : Orders U V a) (j : Fin 8) :
    parity (L.cols j).val = if j.val < 4 then 0 else 1 := by
  have h := joined_tags V 0 L.P L.N j
  rw [show opp (0 : Fin 2) = 1 by decide] at h
  exact h

theorem row_short (L : Orders U V a) (i : Fin 2) :
    L.x (Fin.natAdd 6 i) = ((L.Y i).val - L.mid)/L.step := by
  unfold x rows
  rw [joined_right, onLayer_residue]

theorem col_even (L : Orders U V a) (i : Fin 4) :
    L.w (i.castAdd 4) = L.step*((L.P i).val - L.center) := by
  unfold w cols
  rw [joined_left, onLayer_residue]

theorem col_odd (L : Orders U V a) (i : Fin 4) :
    L.w (Fin.natAdd 4 i) = L.step*((L.N i).val - L.center) := by
  unfold w cols
  rw [joined_right, onLayer_residue]

theorem dyad (L : Orders U V a) : L.x 6 = 1 ∧ L.x 7 = -1 := by
  have h2 : (2 : K) ≠ 0 := by decide
  change L.x (Fin.natAdd 6 (0 : Fin 2)) = 1 ∧ L.x (Fin.natAdd 6 (1 : Fin 2)) = -1
  rw [row_short, row_short]
  constructor <;> apply (div_eq_iff L.step_ne).mpr <;>
    unfold mid step <;> field_simp <;> ring

theorem physical_row (L : Orders U V a) (i : Fin 8) :
    keyResidue (L.rows i).val = L.mid + L.step * L.x i := by
  unfold x
  rw [mul_comm L.step, div_mul_cancel₀ _ L.step_ne]
  ring

theorem physical_col (L : Orders U V a) (j : Fin 8) :
    keyResidue (L.cols j).val = L.center + L.step⁻¹ * L.w j := by
  unfold w
  rw [← mul_assoc, inv_mul_cancel₀ L.step_ne, one_mul]
  ring

end Orders

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
