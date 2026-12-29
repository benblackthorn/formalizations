module

import RFT41C14Select
public import Cyc22EraseFourWeighted

public section
open Cyc22.Rect.Grading.Regular.Singleton (factorBit)

open RF.T41.Fourteen.Newton renaming opp → other

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover

/-- Nonzero vector supported on V and annihilated on A. -/
structure Null (q : ℂ) (A V : Finset G) (f : G → ℂ) : Prop where
  active : f ≠ 0
  off : ∀ i, i ∉ V → f i = 0
  ann : ∀ i ∈ A, atRow q f i = 0

/-- The two physical polarities both reduce to this one defect at key one. -/
structure Slot (q : ℂ) (w : MapKey) (p : LayerPair) (y z : Line) : Prop where
  active : ¬ ((∀ i, y i = 0) ∧ (∀ i, z i = 0))
  missing : ∀ h : Key, h ∈ p.1 → y (fld h) = 0
  off : ∀ i : Key, i ∉ p.2 → z (fld i) = 0
  origin : ft q w z 0 = 0
  equal : ∀ t : F, t ≠ 1 → ft q w y t = X t * ft q w z t

variable {q : ℂ} {A V : Finset G}

theorem val_ne (hq : IsPrimitiveRoot q 22) (i : F) : val q i ≠ 0 := by
  intro h
  have e := val_cancel hq i
  rw [h, mul_zero] at e
  exact zero_ne_one e

theorem wave_nz (hq : IsPrimitiveRoot q 22) (w : MapKey) (i : F) : Sound.wave q w i ≠ 0 :=
  val_ne hq _

theorem sign_square (r k : Bool) : sign r k * sign r k = 1 := by
  cases r <;> cases k <;> simp [sign,factorBit]

/-- Column component with its parity sign and translation phase. -/
@[expose] def colPart (q : ℂ) (r : Bool) (w : MapKey) (f : G → ℂ) (k : Bool) : Line :=
  fun i => sign r k * val q (fld w.1 * i) * f (Split.tag k i)

/-- Row component with its parity sign and affine coordinate change. -/
@[expose] def rowPart (k : Bool) (w : MapKey) (f : G → ℂ) (r : Bool) : Line :=
  fun i => sign r k * f (Split.tag r (aff w i))

theorem col_inverse (hq : IsPrimitiveRoot q 22) (r k : Bool) (w : MapKey) (f : G → ℂ) :
    columns q r k w (colPart q r w f k) (colPart q r w f (!k)) = f := by
  have e (b : Bool) (i : F) :
      sign r b * val q (-(fld w.1 * i)) * colPart q r w f b i = f (Split.tag b i) := by
    calc
      _ = (sign r b * sign r b) * (val q (-(fld w.1 * i)) * val q (fld w.1 * i)) *
            f (Split.tag b i) := by unfold colPart; ring
      _ = _ := by rw [sign_square, val_cancel hq, one_mul, one_mul]
  funext t
  rcases positions k t with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · erw [columns_read, ite_eq_left rfl]; exact e _ _
  · erw [columns_read, ite_eq_right (other k)]; exact e _ _

theorem row_inverse (r k : Bool) (w : MapKey) (f : G → ℂ) :
    rows r k w (rowPart k w f r) (rowPart k w f (!r)) = f := by
  have e (b : Bool) (i : F) : sign b k * rowPart k w f b i = f (Split.tag b (aff w i)) := by
    rw [rowPart, ← mul_assoc, sign_square, one_mul]
  funext t
  rcases mapped_positions w r t with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · erw [rows_read, ite_eq_left rfl]; exact e _ _
  · erw [rows_read, ite_eq_right (other r)]; exact e _ _

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
end
