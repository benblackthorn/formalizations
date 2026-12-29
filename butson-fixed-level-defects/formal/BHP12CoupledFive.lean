module

public import BHP12CoupledAtom
public import BHP12ClockWords
public import BHT11BaseAdapter
public import BHP12ExceptionalClock

public section

/- Original exceptional fibre 1. The matrix and coefficient are fixed.
   No re-anchoring, transpose or new choice of a unit per atom. -/
noncomputable section

namespace Butson.DirectionLaw.Modes.Quintic
open Butson.DirectionLaw.Exceptional
open Butson.SheetMeasure
open Butson.ShiftChart.BaseComparison (exceptional)

/- The carrier of ZMod 5 reduces to Fin 5. Check the arithmetic
   explicitly as well; no identification via cardinality. -/
/-- Interpret a five-valued index as a residue modulo five. -/
@[expose] def residue (x : F) : ZMod 5 := x
/-- Read a quintic residue as its finite index. -/
@[expose] def digit (x : ZMod 5) : F := x

theorem residue_sub : ∀ x y : F, residue x - residue y = residue (x-y) := by decide
theorem residue_mul : ∀ x y : F, residue x * residue y = residue (x*y) := by decide

private theorem both : ∀ w : F, w ≠ 0 →
    residue (Clock.unitOf w) * residue w = 1 ∧
    residue w * residue (Clock.unitOf w) = 1 := by decide

private theorem solves : ∀ a b : F, residue a * residue b = 1 →
    b ≠ 0 ∧ residue (Clock.unitOf b) = residue a := by decide

/-- Identify a clock letter with the physical unit whose inverse is that letter. -/
def physicalUnit : Words.Letter ≃ (ZMod 5)ˣ where
  toFun w := ⟨residue (Clock.unitOf w.val),residue w.val,
    (both w.val w.property).1,(both w.val w.property).2⟩
  invFun u := ⟨digit u.inv,(solves (digit u.val) (digit u.inv) u.val_inv).1⟩
  left_inv _ := Subtype.ext rfl
  right_inv u := Units.ext (solves (digit u.val) (digit u.inv) u.val_inv).2

theorem unit_value (w : Words.Letter) :
    (physicalUnit w).val = residue (Clock.unitOf w.val) := by rfl

theorem unit_inverse (w : Words.Letter) : (physicalUnit w).inv = residue w.val := by rfl

/-- The clock value w=1 selects the physical unit 1.  No unfolding of
    the private inverse or the constructor proofs is needed downstream. -/
theorem physicalUnit_one : physicalUnit ⟨1,by decide⟩ = 1 := by
  let w : Words.Letter := ⟨1,by decide⟩
  change physicalUnit w = 1
  have h : (physicalUnit w).inv = 1 := unit_inverse w
  have e := (physicalUnit w).val_inv
  rw [h, mul_one] at e
  exact Units.ext e

/-- Fourier mode of the order-25 matrix indexed by four quintic digits. -/
@[expose] def slotAtom (z : Slot) : Cell 5 → ℂ :=
  atom (positive 5) (residue z.1) (residue z.2.1) (residue z.2.2.1) (residue z.2.2.2)

end Butson.DirectionLaw.Modes.Quintic
