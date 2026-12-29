module

public import Cyc22PaleySevenFiveUnroll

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

/-- Prescribed first five powers with odd terms zero and even terms minus one and one. -/
structure Target (P : ℕ → F) : Prop where
  one : P 1 = 0
  two : P 2 = -1
  three : P 3 = 0
  four : P 4 = 1
  five : P 5 = 0

theorem solve_step {k a c x : F} (hu : k ≠ 0) (hs : k*a+c = 0)
    (ht : k*x+c = 0) : x = a :=
  mul_left_cancel₀ hu (add_right_cancel (ht.trans hs.symm))

theorem solve_zero {k x : F} (hu : k ≠ 0) (ht : k*x = 0) : x = 0 :=
  (mul_eq_zero.mp ht).resolve_left hu

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
