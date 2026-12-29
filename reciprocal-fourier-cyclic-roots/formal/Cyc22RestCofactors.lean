module

public import Cyc22RestPowers
public import Cyc22DigitsLabelCentralFlatStencil

/-! Pass integral cofactor cancellation to exact powers of the original exponents. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open CentralFold

attribute [local instance] primeFact

variable {R : Type} [CommRing R] {q : C22ProjectiveRoot}

/-- Sum of the three signed turn differences. -/
@[expose] def combine (f : F → R) (a i j k x y z t : F) : R :=
  gap f a i j k t x + gap f a i j k t y + gap f a i j k t z

theorem combine_at (g : F → R) (a i j k x y z t : F) :
    pairWith g (combine spot a i j k x y z t) = combine g a i j k x y z t := by
  simp only [combine, gap, turn, triple, map_sub, map_add, pair_spot]

theorem zero_powers {a i j k x y z t : F} (h : combine (capWave q) a i j k x y z t = 0)
    (n : ℕ) : combine (powAt n) a i j k x y z t = 0 := by
  let w := combine spot a i j k x y z t
  have hm : massAt w = massAt 0 := by
    rw [map_zero]
    unfold massAt w
    rw [combine_at]
    simp only [combine, gap, turn, triple, sub_self, add_zero]
  have hv : priceAt q 1 w = priceAt q 1 0 := by
    rw [map_zero]
    unfold priceAt w
    rw [combine_at]
    simpa only [one_mul] using h
  have hz : w = 0 := (price_exact q (by decide : (1 : F) ≠ 0) hm).mp hv
  rw [← combine_at]
  change pairWith (powAt n) w = 0
  rw [hz, map_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
