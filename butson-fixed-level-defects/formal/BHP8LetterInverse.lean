module

public import BHP8SixMoment
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import BHT1LiteralGram
import BHC5RationalRows
import BHC5Rectangle

public section

/- Both cells are (row,column). On exchanging the two cells the
   rectangle is unchanged. Reversing the unit, and only that
   reversal, accounts for the complex conjugation. -/
namespace Butson.EightMoment.PeakBridge.Joint

open Butson.SheetMeasure
open Butson.TensorScale.Literal (all_balanced)
open Cyclo (twist)
open scoped ComplexConjugate

variable (u v : (ZMod 8)ˣ)

private theorem reverse_entry (hv : u.val.val + v.val.val = 8) (i j : Fin 6) :
    twist H v i j = conj (twist H u i j) := by
  have prod : twist H u i j * twist H v i j = 1 := by
    change H i j ^ u.val.val * H i j ^ v.val.val = 1
    rw [← pow_add, hv, at_level]
  have flat := (all_balanced (primitive 8) at_level gram u).flat i j
  calc
    _ = (twist H u i j * conj (twist H u i j)) * twist H v i j := by
      rw [flat, one_mul]
    _ = (twist H u i j * twist H v i j) * conj (twist H u i j) := by ac_rfl
    _ = _ := by rw [prod, one_mul]

theorem reverse_matrix (hv : u.val.val + v.val.val = 8) :
    B v = (B u).conjTranspose := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [Matrix.conjTranspose_apply, Complex.star_def]
  let X := twist H u
  let Y := twist H v
  have e (a b : Fin 6) : Y a b = conj (X a b) := reverse_entry u v hv a b
  change (Fintype.card (Fin 6) : ℂ)⁻¹ *
      (Y i l * conj (Y k l) * Y k j * conj (Y i j)) =
    conj ((Fintype.card (Fin 6) : ℂ)⁻¹ *
      (X k j * conj (X i j) * X i l * conj (X k l)))
  simp only [e, map_mul, map_inv₀, Complex.conj_natCast, starRingEnd_self_apply]
  ac_rfl

theorem reverse_product (hv : u.val.val + v.val.val = 8) : B u * B v = 1 := by
  rw [reverse_matrix u v hv]
  have hu := all_balanced (primitive 8) at_level gram u
  exact rectangle_unitary (A := twist H u) hu.flat hu.rows hu.cols

end Butson.EightMoment.PeakBridge.Joint
