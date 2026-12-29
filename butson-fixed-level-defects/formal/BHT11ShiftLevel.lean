module

public import BHT11ShiftSeed
public import BHC5BalanceTensor
public import BHP3LevelCross
public import BHC5RationalRows

import BHT11ShiftGram
import BHT11OriginalLevel

public section

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

/-! The phase changes, never the ordered axes or the matrix data.
No dimension or certificate assumption is needed here. -/
noncomputable section
open Butson.FourierLetter Butson.SheetMeasure
namespace Butson.ShiftChart

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable {ξ : ℂ}

theorem twist_seed (ξ : ℂ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (u : (ZMod ℓ)ˣ) :
    Cyclo.twist (seed ξ π D) u = seed (Cyclo.conjugate ξ u) π D := by
  apply Matrix.ext
  intro i j
  change (ξ ^ (exponent π D i j).val) ^ (u : ZMod ℓ).val =
    (ξ ^ (u : ZMod ℓ).val) ^ (exponent π D i j).val
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

theorem twist_balanced (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (u : (ZMod ℓ)ˣ) :
    Physical.Balanced (Cyclo.twist (seed ξ π D) u) := by
  rw [twist_seed]
  exact balanced (Cyclo.primitive hz u) π D

theorem least (hz : IsPrimitiveRoot ξ 5) (π : F → Equiv.Perm F) (D : F → F → F) :
    IsLeast (BHP3Rect.Level.attainable (seed ξ π D)) 5 :=
  PrescribedFixture.least_five (entries hz π D) (balanced hz π D) order

end Butson.ShiftChart
end
