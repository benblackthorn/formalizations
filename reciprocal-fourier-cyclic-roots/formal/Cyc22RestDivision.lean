module

public import Cyc22RestSquare

/-! The sextic division is over the original prime, with degrees five to zero retained. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

/-- Sextic with fixed quartic and quadratic coefficients. -/
@[expose] def mainPoly (r w j z : F) : F :=
  z^6 + 2*z^4 + r*z^3 + 8*z^2 + w*z + j

/-- Quintic used as the candidate quotient for the sextic. -/
@[expose] def quotientPoly (r w z : F) : F := z^5-2*z^3-r*z^2-4*z+4*r-w

/-- Indexed coefficients of the candidate polynomial remainder. -/
@[expose] def remPoly (r w j : F) : ℕ → F
  | 0 => j*(4*r-w)
  | 1 => w*(4*r-w)-4*j+1
  | 2 => 32*r-12*w-r*j
  | 3 => 4*r^2-2*r*w-32-2*j
  | 4 => -4*r-4*w
  | 5 => j-24-r^2
  | _ => 0

theorem division (r w j z : F) :
    view (remPoly r w j) 6 z = mainPoly r w j z*quotientPoly r w z - (z^11-z) := by
  rw [unfold6]
  simp only [remPoly,mainPoly,quotientPoly]
  ring

theorem three_coefficients {S : Keys} {r w j : F} (h : S.card = 6)
    (hh : ∀ z ∈ S, mainPoly r w j z = 0) :
    j-24-r^2 = 0 ∧ -4*r-4*w = 0 ∧ 4*r^2-2*r*w-32-2*j = 0 := by
  have ht (z : F) (hz : z ∈ S) : view (remPoly r w j) 6 z = 0 := by
    have hp : z^11 = z := ZMod.pow_card z
    rw [division,hh z hz,hp,sub_self,zero_mul,sub_zero]
  have hg := IntegralJet.test (remPoly r w j) (le_of_eq h.symm) ht
  exact ⟨hg 5 (by decide),hg 4 (by decide),hg 3 (by decide)⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
