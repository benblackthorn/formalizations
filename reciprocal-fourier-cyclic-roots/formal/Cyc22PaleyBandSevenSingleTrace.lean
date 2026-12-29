module

public import Cyc22PaleyBandSevenSingleCofactor

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

/-- Characterization of the sign set as the roots of a monic cubic. -/
abbrev SignCubic (N : Keys) (p q r : F) :=
  ∀ x : F, x ∈ N ↔ x^3-p*x^2+q*x-r = 0

theorem sign_cubic (x y z : F) :
    SignCubic {x,y,z} (x+y+z) (x*y+x*z+y*z) (x*y*z) := by
  intro t
  rw [show t^3-(x+y+z)*t^2+(x*y+x*z+y*z)*t-x*y*z =
    (t-x)*(t-y)*(t-z) by ring]
  simp only [Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,sub_eq_zero,or_assoc]

/-- Adjusted quadratic coefficient discrepancy. -/
abbrev quadDiff (A p q : F) := sq A p q - q + 2*p^2
/-- Adjusted linear coefficient discrepancy. -/
abbrev lineDiff (A B p q r : F) := lineP A B p q r - 2*p*q + r
/-- Adjusted constant coefficient discrepancy. -/
abbrev constDiff (A B C p q r : F) := cn A B C p q r + 2*p*r

variable {N : Keys} {A B C p q r : F}

theorem outside_value (g : SignCubic N p q r) {x : F} (hx : x ∈ N) :
    outside A B C p q r x = quadDiff A p q*x^2 +
      lineDiff A B p q r*x + constDiff A B C p q r := by
  simp only [outside,quadDiff,lineDiff,constDiff]
  linear_combination (x+2*p)*(g x).mp hx

theorem outside_zero (hs : Signature A B C) (g : SignCubic N p q r)
    (hd : DividesCoform A B C p q r) {x : F} (hx : x ∉ N) :
    weight A B C x * outside A B C p q r x = 0 := by
  by_cases hh : weight A B C x = 0
  · rw [hh,zero_mul]
  have he := rem_identity A B C p q r x
  rw [hd.1,hd.2.1,hd.2.2,site_outside hs hh] at he
  have hu : x^3-p*x^2+q*x-r ≠ 0 := fun h => hx ((g x).mpr h)
  have ho : outside A B C p q r x = 0 := by
    apply mul_left_cancel₀ hu
    unfold outside
    linear_combination -he
  rw [ho,mul_zero]

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
