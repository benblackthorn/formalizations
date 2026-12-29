module

public import BHClockPlacementPower
public import Mathlib.Data.ZMod.Units

public section

/- Reduce the shared Galois letter on the lower-level matrix only.
   Its Fourier label must stay in ZMod q at every occurrence. -/
noncomputable section

namespace Butson.ClockPlacement
open Butson.FourierLetter Butson.SheetMeasure

variable {I : Type} {q m : ℕ} [NeZero q] [NeZero m] {ξ : ℂ}

omit [NeZero m] in
private theorem short_power {z : ℂ} (hm : z ^ m = 1) (n : ℕ) :
    z ^ n = z ^ (n % m) := by
  calc
    z ^ n = z ^ (n % m + m * (n / m)) :=
      congrArg (fun k : ℕ => z ^ k) (Nat.mod_add_div n m).symm
    _ = z ^ (n % m) := by rw [pow_add, pow_mul, hm, one_pow, mul_one]

omit [NeZero m] in
theorem seed_twist (h : m ∣ q) (s : (ZMod q)ˣ) (H : Matrix I I ℂ)
    (hm : ∀ i j, H i j ^ m = 1) :
    Cyclo.twist H s = Cyclo.twist H (ZMod.unitsMap h s) := by
  have red : (↑(ZMod.unitsMap h s) : ZMod m) = (s.val.val : ZMod m) := by
    rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
  have e := congrArg (fun x : ZMod m => x.val) red
  change (ZMod.unitsMap h s).val.val = (s.val.val : ZMod m).val at e
  rw [ZMod.val_natCast] at e
  apply Matrix.ext
  intro i j
  change H i j ^ s.val.val = H i j ^ (ZMod.unitsMap h s).val.val
  rw [e]
  exact short_power (hm i j) s.val.val

variable [Fintype I]

omit [NeZero m] in
theorem outside_letter (hz : IsPrimitiveRoot ξ q) (h : m ∣ q) (s : (ZMod q)ˣ)
    (H : Matrix I I ℂ) (hm : ∀ i j, H i j ^ m = 1)
    (r : ℕ) (i j k l : Fin r → I) (a b c d : ZMod q) :
    rectangle (Cyclo.twist (attachClock q ξ (BHT1TensorStatement.power H r)) s)
        ((i,a),(j,b)) ((k,c),(l,d)) =
      (∏ n, rectangle (Cyclo.twist H (ZMod.unitsMap h s)) (i n,j n) (k n,l n)) *
        ((q : ℂ)⁻¹ * tone ξ (s.val*(a-c)*(d-b))) := by
  rw [outside_power_rectangle hz, seed_twist h s H hm]

end Butson.ClockPlacement
