module

public import BHP9ClockPhysical
public import BHP9ClockMove
public import BHP9ClockEigen

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

public section

/- Restore original row/column labels and combine the clock phases. -/
noncomputable section
namespace BHP9.Clock.Grid
open Butson.SheetMeasure.Partial renaming Sites → Site
open Butson.FourierLetter (tone tone_add)
open Butson.SheetMeasure (rectangle)
open Butson.SheetMeasure.Partial (raw)
open Butson.SheetMeasure.Cyclo (twist)
open Butson.TensorScale.Literal.Bridge (letters)
open ProductFrame (phase)

variable {q r : ℕ} [NeZero q] {η : ℂ}

/-- Separate a word of frequency pairs into its row and column words. -/
def labels (q r : ℕ) : (Fin r → Site q) ≃ Pair q r where
  toFun z := (fun i => (z i).1, fun i => (z i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem tone_sum (hz : IsPrimitiveRoot η q)
    (f : Fin r → ZMod q) (s : Finset (Fin r)) :
    (∏ i ∈ s, tone η (f i)) = tone η (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, tone, ZMod.val_zero, pow_zero]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, tone_add hz]

theorem reciprocal (hz : IsPrimitiveRoot η q) (z : Fin r → Site q)
    (u : (ZMod q)ˣ) :
    phase (gain η u) z * cancel η (tag (labels q r z)) u = 1 := by
  let a : ZMod q := ↑(u⁻¹)
  let t := tag (labels q r z)
  have h : phase (gain η u) z = tone η (t * a) := by
    change (∏ i, tone η ((z i).1 * (z i).2 * a)) =
      tone η ((∑ i, (z i).1 * (z i).2) * a)
    rw [Finset.sum_mul]
    exact tone_sum hz (fun i => (z i).1 * (z i).2 * a) Finset.univ
  change phase (gain η u) z * tone η (-t * a) = 1
  calc
    _ = tone η (t * a + -t * a) := by rw [h, tone_add hz]
    _ = tone η (0 : ZMod q) := by rw [neg_mul, add_neg_cancel]
    _ = 1 := by simp only [tone, ZMod.val_zero, pow_zero]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Reorder each pair of physical indices into a seed cell and a Fourier cell. -/
def sites (I : Type) (q : ℕ) :
    ((I × ZMod q) × (I × ZMod q)) ≃ ((I × I) × Site q) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun y := ((y.1.1,y.2.1),(y.1.2,y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq I] in
private theorem product_rectangle (H : Matrix I I ℂ)
    (D : Matrix (ZMod q) (ZMod q) ℂ) (x y : (I × ZMod q) × (I × ZMod q)) :
    rectangle (Matrix.of fun i j : I × ZMod q => H i.1 j.1 * D i.2 j.2) x y =
      rectangle H (sites I q x).1 (sites I q y).1 *
      rectangle D (sites I q x).2 (sites I q y).2 := by
  change rectangle (Matrix.of fun i j : I × ZMod q => H i.1 j.1 * D i.2 j.2) x y =
    rectangle H (x.1.1,x.2.1) (y.1.1,y.2.1) *
    rectangle D (x.1.2,x.2.2) (y.1.2,y.2.2)
  simp only [rectangle, Matrix.of_apply, map_mul,
    Fintype.card_prod, Nat.cast_mul, mul_inv_rev]
  ring

omit [DecidableEq I] in
theorem cells (H : Matrix I I ℂ) (η : ℂ) (u : (ZMod q)ˣ)
    (x y : (I × ZMod q) × (I × ZMod q)) :
    letters q (inflate q H η) u x y =
      letters q H u (sites I q x).1 (sites I q y).1 *
      rectangle (raw η u) (sites I q x).2 (sites I q y).2 := by
  have entry : twist (inflate q H η) u =
      Matrix.of fun i j : I × ZMod q => twist H u i.1 j.1 * raw η u i.2 j.2 := by
    apply Matrix.ext
    intro i j
    exact mul_pow (H i.1 j.1) (η ^ (i.2 * j.2).val) (u : ZMod q).val
  unfold letters
  rw [entry]
  exact product_rectangle _ _ x y

end BHP9.Clock.Grid
end
