module

public import BHT11ShiftSeed
public import BHT11ClockDetect
public import BHC5BalanceTensor
public import BHC5RationalRows
public import BHP3LevelCross

import BHT11ShiftLevel
import BHT11ClockLetters
import BHC5RawUnitBalance

public section

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

/-! A single ordered seed and r copies of the ordinary prime clock.
The same u raises every factor, including when r = 0. -/
noncomputable section
open Butson.FourierLetter Butson.SheetMeasure
open Butson.PrimeClock
namespace Butson.ShiftChart

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable {I : Type} {ξ : ℂ} {H : Matrix I I ℂ}

theorem paired_twist (ξ : ℂ) (u : (ZMod ℓ)ˣ) (H : Matrix I I ℂ) (r : ℕ) :
    Cyclo.twist (paired (p := ℓ) (r := r) H ξ) u =
      paired (p := ℓ) (r := r) (Cyclo.twist H u) (Cyclo.conjugate ξ u) := by
  apply Matrix.ext
  intro x y
  change (H x.1 y.1 * wave ξ x.2 y.2) ^ (u : ZMod ℓ).val =
    H x.1 y.1 ^ (u : ZMod ℓ).val * wave (Cyclo.conjugate ξ u) x.2 y.2
  rw [mul_pow]
  apply congrArg (fun z => H x.1 y.1 ^ (u : ZMod ℓ).val * z)
  unfold wave
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  unfold tone Cyclo.conjugate
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

variable [Fintype I] [DecidableEq I]

theorem paired_balanced (hz : IsPrimitiveRoot ξ ℓ) (hb : Physical.Balanced H) (r : ℕ) :
    Physical.Balanced (paired (p := ℓ) (r := r) H ξ) := by
  have base := Physical.raw_balanced hz 1
  rw [Partial.raw_one hz] at base
  exact Physical.balanced_pair hb (Physical.balanced_tensor base r)

theorem paired_twist_balanced (hz : IsPrimitiveRoot ξ ℓ) (u : (ZMod ℓ)ˣ)
    (hb : Physical.Balanced (Cyclo.twist H u)) (r : ℕ) :
    Physical.Balanced (Cyclo.twist (paired (p := ℓ) (r := r) H ξ) u) := by
  rw [paired_twist]
  exact paired_balanced (Cyclo.primitive hz u) hb r

theorem paired_order (r : ℕ) : Fintype.card ((AxisAt ℓ) × Word ℓ r) = ℓ^2 * ℓ^r := by
  rw [Fintype.card_prod, prime_order]
  unfold Word
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem paired_least (hz : IsPrimitiveRoot ξ 5) (π : F → Equiv.Perm F)
    (D : F → F → F) (r : ℕ) :
    IsLeast (BHP3Rect.Level.attainable (paired (p := 5) (r := r) (seed ξ π D) ξ)) 5 := by
  constructor
  · refine ⟨by decide, fun _ => 1, fun _ => 1, fun _ => by simp, fun _ => by simp, ?_⟩
    intro i j
    rw [one_mul, mul_one]
    exact paired_root (r := r) hz (dvd_refl 5) _ (entries hz π D) i j
  · rintro k ⟨hk, R, C, hR, hC, e⟩
    let z : Word 5 r := 0
    have zero : wave ξ z z = 1 := by simp [wave, tone, z]
    refine (least hz π D).2 (show k ∈ BHP3Rect.Level.attainable (seed ξ π D) from ?_)
    refine ⟨hk, fun i => R (i,z), fun j => C (j,z), fun i => hR (i,z),
      fun j => hC (j,z), ?_⟩
    intro i j
    have slice := e (i,z) (j,z)
    change (R (i,z) * (seed ξ π D i j * wave ξ z z) * C (j,z)) ^ k = 1 at slice
    rw [zero, mul_one] at slice
    exact slice

end Butson.ShiftChart
end
