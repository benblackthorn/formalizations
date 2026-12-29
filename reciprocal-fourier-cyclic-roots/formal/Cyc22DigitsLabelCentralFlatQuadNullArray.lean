module

public import Cyc22DigitsLabelCentralFlatQuadTravelArray

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {x w a₀ d : F} {p : Masks} {b₀ c₀ : Bool} {y t : Quartet} {N : Keys}

variable {X Y : Array11} {u v : F} {E : Keys}

theorem cast_null (q : C22ProjectiveRoot) (x w : F) (ha : a₀ ≠ 0) (hd : d ≠ 0)
    (hx : zeroMass X) (s : F) :
    castWord q x a₀ w d X (changeKey x a₀ s) = 0 ↔ X s = 0 := by
  rw [cast_slot q x w d ha,exact_null q (mul_ne_zero hd ha) (hx s)]

theorem cast_plus (q : C22ProjectiveRoot) (x w : F) (ha : a₀ ≠ 0) (hd : d ≠ 0)
    (hx : zeroMass X) (hy : zeroMass Y) (s : F) :
    ft q (castWord q x a₀ w d X + castWord q x a₀ w d Y) (changeKey w d s) = 0 ↔
      frequency X s + frequency Y s = 0 := by
  have hz : massAt (frequency X s + frequency Y s) = 0 := by
    rw [map_add,frequency_mass hx,frequency_mass hy,add_zero]
  rw [ft_add,Pi.add_apply,cast_at q x w d ha,cast_at q x w d ha,← add_mul,← map_add,
    exact_null q (mul_ne_zero hd ha) hz]

theorem cast_minus (q : C22ProjectiveRoot) (x w : F) (ha : a₀ ≠ 0) (hd : d ≠ 0)
    (hx : zeroMass X) (hy : zeroMass Y) (s : F) :
    ft q (castWord q x a₀ w d X - castWord q x a₀ w d Y) (changeKey w d s) = 0 ↔
      frequency X s - frequency Y s = 0 := by
  have hz : massAt (frequency X s - frequency Y s) = 0 := by
    rw [map_sub,frequency_mass hx,frequency_mass hy,sub_zero]
  rw [ft_sub,Pi.sub_apply,cast_at q x w d ha,cast_at q x w d ha,← sub_mul,← map_sub,
    exact_null q (mul_ne_zero hd ha) hz]

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
