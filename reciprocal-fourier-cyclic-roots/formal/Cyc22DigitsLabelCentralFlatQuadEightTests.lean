module

public import Cyc22DigitsLabelCentralFlatQuadEdgeSpecialize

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

/-- Power of two modulo twenty-three indexed by a residue representative. -/
abbrev point23 (x : F) := (2 : ZMod 23)^x.val

theorem point23_char (i j : F) : point23 (i+j) = point23 i * point23 j := by
  have hh : (2 : ZMod 23)^11 = 1 := by decide +kernel
  have hm (m : ℕ) : (2 : ZMod 23)^(m%11) = 2^m := by
    calc
      _ = (2 : ZMod 23)^(m%11)*(2^11)^(m/11) := by rw [hh,one_pow,mul_one]
      _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  rw [point23,ZMod.val_add,hm,pow_add]

/-- Volume of the edge matrix evaluated at powers of two modulo twenty-three. -/
abbrev check23 (y t : Quartet) (N : Keys) := volume (atCell point23 y t N)

theorem aligned0 : check23 (cloud 0) (cloud 0) (flags 0) = 4 := by decide +kernel

theorem aligned1 : check23 (cloud 1) (cloud 1) (flags 0) = 18 := by decide +kernel

theorem aligned2 : check23 (cloud 2) (cloud 2) (flags 0) = 1 := by decide +kernel

theorem aligned3 : check23 (cloud 3) (cloud 3) (flags 0) = 18 := by decide +kernel

theorem radial0 : check23 (cloud 0) (raised 0) (flags 1) = 20 := by decide +kernel

theorem radial1 : check23 (cloud 1) (raised 1) (flags 1) = 21 := by decide +kernel

theorem shared3 : check23 (cloud 1) (cloud 0) (flags 3) = 17 := by decide +kernel

theorem shared4 : check23 (cloud 1) (cloud 0) (flags 4) = 7 := by decide +kernel

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
