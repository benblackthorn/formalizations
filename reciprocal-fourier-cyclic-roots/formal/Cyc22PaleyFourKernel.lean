module

public import Cyc22PaleyFourMoment

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Vandermonde product on zero and two residues. -/
@[expose] def fourV (i j : F) : F := i*j*(j-i)

/-- Third, fourth and sixth translated power moments of the same
two-axis determinant. No division by a polynomial or a factorial. -/
theorem four_at_three (s i j a b : F) :
    fourMinor (fun t => t^3) s i j a b = 3*fourV a b*fourV i j := by
  unfold fourMinor fourCell fourV
  ring

theorem four_at_four (s i j a b : F) :
    fourMinor (fun t => t^4) s i j a b =
      fourV a b * fourV i j * (12*s+4*(a+b)*(i+j)) := by
  unfold fourMinor fourCell fourV
  ring

/-- m,d are the sum and product of a,b. The two remaining
parameters are the sum and product of the selected column sites. -/
@[expose] def fourK (s m d n e : F) : F :=
  60*s^3 + 60*s^2*m*n + 30*s*((m^2-d)*(n^2-e)+2*d*e) +
    6*(m^3-2*m*d)*(n^3-2*n*e) + 15*m*d*n*e

theorem four_at_six (s i j a b : F) :
    fourMinor (fun t => t^6) s i j a b =
      fourV a b * fourV i j * fourK s (a+b) (a*b) (i+j) (i*j) := by
  unfold fourMinor fourCell fourV fourK
  ring

theorem four_v_ne {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    fourV a b ≠ 0 :=
  mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hab.symm)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
