module

public import Cyc22PaleySevenFiveWindowPrice

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

namespace Pulse

theorem mul0 (x y : Pulse) :
    (x*y).read 0 =
      x.read 0 * y.read 0 := by
  rw [Pulse.mul]
  norm_num [Finset.sum_range_succ,Nat.choose]

theorem mul1 (x y : Pulse) :
    (x*y).read 1 =
      x.read 0 * y.read 1 +
      x.read 1 * y.read 0 := by
  rw [Pulse.mul]
  norm_num [Finset.sum_range_succ,Nat.choose]

theorem mul2 (x y : Pulse) :
    (x*y).read 2 =
      x.read 0 * y.read 2 +
      2 * x.read 1 * y.read 1 +
      x.read 2 * y.read 0 := by
  rw [Pulse.mul]
  norm_num [Finset.sum_range_succ,Nat.choose]; ring

theorem mul3 (x y : Pulse) :
    (x*y).read 3 =
      x.read 0 * y.read 3 +
      3 * x.read 1 * y.read 2 +
      3 * x.read 2 * y.read 1 +
      x.read 3 * y.read 0 := by
  rw [Pulse.mul]
  norm_num [Finset.sum_range_succ,Nat.choose]; ring

theorem mul4 (x y : Pulse) :
    (x*y).read 4 =
      x.read 0 * y.read 4 +
      4 * x.read 1 * y.read 3 +
      6 * x.read 2 * y.read 2 +
      4 * x.read 3 * y.read 1 +
      x.read 4 * y.read 0 := by
  rw [Pulse.mul]
  norm_num [Finset.sum_range_succ,Nat.choose]; ring

theorem mul5 (x y : Pulse) :
    (x*y).read 5 =
      x.read 0 * y.read 5 +
      5 * x.read 1 * y.read 4 +
      10 * x.read 2 * y.read 3 +
      10 * x.read 3 * y.read 2 +
      5 * x.read 4 * y.read 1 +
      x.read 5 * y.read 0 := by
  rw [Pulse.mul]
  norm_num [Finset.sum_range_succ,Nat.choose]; ring

theorem mul6 (x y : Pulse) :
    (x*y).read 6 =
      x.read 0 * y.read 6 +
      6 * x.read 1 * y.read 5 +
      15 * x.read 2 * y.read 4 +
      20 * x.read 3 * y.read 3 +
      15 * x.read 4 * y.read 2 +
      6 * x.read 5 * y.read 1 +
      x.read 6 * y.read 0 := by
  rw [Pulse.mul]
  norm_num [Finset.sum_range_succ,Nat.choose]; ring

end Pulse

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
