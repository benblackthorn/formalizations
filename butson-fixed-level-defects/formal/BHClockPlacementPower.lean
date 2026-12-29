module

public import BHT1TensorStatement

public import BHClockPlacementRectangle
public import Mathlib.Data.Fintype.Pi

import Mathlib.Data.Fintype.BigOperators

public section

/- Ordinary word tensors, including the two different placements.
   One exponent s is used everywhere in each twisted letter. -/
noncomputable section

namespace Butson.ClockPlacement
open Butson.FourierLetter Butson.SheetMeasure

variable {I : Type} [Fintype I] {q : ℕ} [NeZero q] {ξ : ℂ}

omit [NeZero q] in
theorem ordinary_rectangle (s : (ZMod q)ˣ) (H : Matrix I I ℂ) (r : ℕ)
    (i j k l : Fin r → I) :
    rectangle (Cyclo.twist (BHT1TensorStatement.power H r) s) (i,j) (k,l) =
      ∏ n, rectangle (Cyclo.twist H s) (i n,j n) (k n,l n) := by
  simp only [rectangle, Cyclo.twist, BHT1TensorStatement.power, Matrix.of_apply, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Finset.prod_pow, inv_pow, map_pow, map_prod]

theorem outside_power_rectangle (hz : IsPrimitiveRoot ξ q) (s : (ZMod q)ˣ)
    (H : Matrix I I ℂ) (r : ℕ) (i j k l : Fin r → I) (a b c d : ZMod q) :
    rectangle (Cyclo.twist (attachClock q ξ (BHT1TensorStatement.power H r)) s)
        ((i,a),(j,b)) ((k,c),(l,d)) =
      (∏ n, rectangle (Cyclo.twist H s) (i n,j n) (k n,l n)) *
        ((q : ℂ)⁻¹ * tone ξ (s.val*(a-c)*(d-b))) := by
  rw [outside_rectangle hz, ordinary_rectangle]

end Butson.ClockPlacement
