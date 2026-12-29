module

import Cyc22PaleySixFieldQuadratic
public import Cyc22PaleyBandSevenSingleDivRem

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming zero_quadratic → quadratic_zero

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

/-- Second power sum in the three cubic parameters. -/
abbrev s2 (p q : F) := p^2-2*q
/-- Third power sum in the three cubic parameters. -/
abbrev s3 (p q r : F) := p^3-3*p*q+3*r
/-- Fourth power sum in the three cubic parameters. -/
abbrev s4 (p q r : F) := p^4-4*p^2*q+2*q^2+4*p*r
/-- Sixth power sum in the three cubic parameters. -/
abbrev s6 (p q r : F) :=
  p^6-6*p^4*q+9*p^2*q^2-2*q^3+6*p^3*r-12*p*q*r+3*r^2

/-- Trace of the quartic weight over the three cubic sites. -/
@[expose] def zeroTrace (A B C p q r : F) : F :=
  s4 p q r + A*s2 p q + B*p + 3*C

/-- Trace of the quartic weight multiplied by the squared argument. -/
@[expose] def twoTrace (A B C p q r : F) : F :=
  s6 p q r + A*s4 p q r + B*s3 p q r + C*s2 p q

variable {A B C x y z : F}

theorem trace_zero (h : x ≠ y) (i : x ≠ z) (k : y ≠ z) :
    mu A B C {x,y,z} 0 = zeroTrace A B C (x+y+z) (x*y+x*z+y*z) (x*y*z) := by
  rw [triple_mu h i k]
  simp only [weight,zeroTrace,s4,s2]
  ring

theorem trace_two (h : x ≠ y) (i : x ≠ z) (k : y ≠ z) :
    mu A B C {x,y,z} 2 = twoTrace A B C (x+y+z) (x*y+x*z+y*z) (x*y*z) := by
  rw [triple_mu h i k]
  simp only [weight,twoTrace,s6,s4,s3,s2]
  ring

theorem trace_recur (h : x ≠ y) (i : x ≠ z) (k : y ≠ z) :
    mu A B C {x,y,z} 3 - (x+y+z)*mu A B C {x,y,z} 2 +
      (x*y+x*z+y*z)*mu A B C {x,y,z} 1 - x*y*z*mu A B C {x,y,z} 0 = 0 := by
  simp only [triple_mu h i k]
  ring

theorem triple_divides (h : Signature A B C) (i : x ≠ y) (j : x ≠ z) (k : y ≠ z)
    (hn : ∀ t ∈ ({x,y,z}:Keys), weight A B C t ≠ 0) :
    DividesCoform A B C (x+y+z) (x*y+x*z+y*z) (x*y*z) := by
  let p := x+y+z
  let q := x*y+x*z+y*z
  let r := x*y*z
  have hz (t : F) (ht : t ∈ ({x,y,z}:Keys)) :
      diff2 A B C p q r*t^2+diff1 A B C p q r*t+diff0 A B C p q r = 0 := by
    have hv : t^3-p*t^2+q*t-r = 0 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> dsimp [p,q,r] <;> ring
    rw [rem_identity,hv,zero_mul,site_outside h (hn t ht),sub_zero]
  exact quadratic_zero i j k (hz x (by simp)) (hz y (by simp)) (hz z (by simp))

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
