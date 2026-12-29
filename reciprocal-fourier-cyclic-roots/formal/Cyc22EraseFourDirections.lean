module

import RFT41C14Select
public import Cyc22EraseFourSites

public section
open Cyc22.Rect.Grading.Regular.Singleton (factorBit)

open RF.T41.Fourteen.Newton renaming opp → other

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame

/-- Columns carry the row-translation inverse. Rows instead use the inverse row frame. -/
@[expose] def columns (q : ℂ) (r k : Bool) (w : MapKey) (y z : Line) (j : G) : ℂ :=
  let t := Split.peel j
  sign r t.1 * val q (-(fld w.1 * fld t.2)) * (if t.1 = k then y (fld t.2) else z (fld t.2))

/-- Two line functions assembled by parity and inverse affine coordinates. -/
@[expose] def rows (r k : Bool) (w : MapKey) (a b : Line) (i : G) : ℂ :=
  let t := Split.peel i
  sign t.1 k * (if t.1 = r then a ((frame w).symm t.2) else b ((frame w).symm t.2))

theorem columns_read (q : ℂ) (r k : Bool) (w : MapKey) (y z : Line) (b : Bool) (t : F) :
    columns q r k w y z (Split.tag b t) =
    sign r b * val q (-(fld w.1 * t)) * (if b = k then y t else z t) := by
  unfold columns
  erw [Split.peel_tag]
  rfl

theorem rows_read (r k : Bool) (w : MapKey) (y z : Line) (a : Bool) (x : F) :
    rows r k w y z (Split.tag a (aff w x)) = sign a k * (if a = r then y x else z x) := by
  have e : (frame w).symm (aff w x) = x := (frame w).symm_apply_apply x
  simp only [rows, Split.peel_tag, e]

theorem sign_ne (r k : Bool) : sign r k ≠ 0 := by cases r <;> cases k <;> simp [sign,factorBit]

theorem cancel_product {q : ℂ} (hq : IsPrimitiveRoot q 22) (s t y u : ℂ) (d : F) :
    (s * val q (-d) * y) * (t * (val q d * u)) = (s * t) * (y * u) := by
  calc
    _ = (val q (-d) * val q d) * ((s * t) * (y * u)) := by ring
    _ = _ := by rw [val_cancel hq, one_mul]

theorem columns_at {q : ℂ} (hq : IsPrimitiveRoot q 22) (r k : Bool)
    (w : MapKey) (y z : Line) (a : Bool) (x : F) :
    atRow q (columns q r k w y z) (Split.tag a (aff w x)) =
    if a = r then ft q w y x + ft q w z x
    else sign true k * (ft q w y x - ft q w z x) := by
  calc
    _ = (sign r k * sign a k) * ft q w y x +
        (sign r (!k) * sign a (!k)) * ft q w z x := by
      rw [atRow, bit_sum k]
      unfold ft
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro t _
        rw [columns_read, ite_eq_left rfl, raw_aff hq]
        exact cancel_product hq _ _ _ _ _
      · apply Finset.sum_congr rfl
        intro t _
        rw [columns_read, ite_eq_right (other k), raw_aff hq]
        exact cancel_product hq _ _ _ _ _
    _ = _ := by cases r <;> cases k <;> cases a <;> simp [sign,factorBit] <;> ring

theorem rows_at {q : ℂ} (hq : IsPrimitiveRoot q 22) (r k : Bool)
    (w : MapKey) (y z : Line) (b : Bool) (i : F) :
    atRow q (rows r k w y z) (Split.tag b i) =
    val q (fld w.1 * i) * (if b = k then ft q w y i + ft q w z i
    else sign r true * (ft q w y i - ft q w z i)) := by
  calc
    _ = (sign r k * sign r b * val q (fld w.1 * i)) * ft q w y i +
        (sign (!r) k * sign (!r) b * val q (fld w.1 * i)) * ft q w z i := by
      rw [atRow, scaled_sum w r]
      unfold ft
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro x _
        rw [rows_read, ite_eq_left rfl, raw_comm, raw_aff hq, mul_comm x i]
        ring
      · apply Finset.sum_congr rfl
        intro x _
        rw [rows_read, ite_eq_right (other r), raw_comm, raw_aff hq, mul_comm x i]
        ring
    _ = _ := by cases r <;> cases k <;> cases b <;> simp [sign,factorBit] <;> ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
end
