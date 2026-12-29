module

public import Cyc22PaleyMixedLine

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Signed pair summation separates at every exponent after the
complex cancellation. -/
@[expose] def crossFactor (a b : ℕ) (t u v r s w : F) : F :=
  t^a * (s^b-w^b) + u^a * (w^b-r^b) + v^a * (r^b-s^b)

/-- Weighted cross factor multiplied by a power of each position. -/
@[expose] def crossAtom (n : F) (a b : ℕ) (t u v r s w i j : F) : F :=
  (n * crossFactor a b t u v r s w * i^a) * j^b

theorem cross_read (P N : Keys) (n : F) (a b : ℕ) (t u v r s w : F) :
    signPair P N (crossAtom n a b t u v r s w) =
      n * crossFactor a b t u v r s w * wordPower P N a * wordPower P N b := by
  have h := signPair_sep P N
    (fun i => (n * crossFactor a b t u v r s w) * i^a) (fun j => j^b)
  rw [signSum_mul] at h
  exact h

/-- Cross factor for a triple and its common translate. -/
@[expose] def shiftFactor (a b : ℕ) (t u v d : F) : F :=
  crossFactor a b t u v (t+d) (u+d) (v+d)

/-- Linear expression in the sum of the original and translated triple. -/
@[expose] def shiftedLinear (t u v d : F) : F :=
  2*(t+u+v)+3*d

/-- Quadratic expression in the three positions and the common displacement. -/
@[expose] def shiftedQuadratic (t u v d : F) : F :=
  threeH t u v + 2*d*(t+u+v) + 2*d^2

theorem cross_four (t u v d : F) :
    shiftFactor 1 3 t u v d + shiftFactor 3 1 t u v d = -(3*d*threeVD t u v) ∧
    shiftFactor 2 2 t u v d = 2*d*threeVD t u v := by
  constructor <;> unfold shiftFactor crossFactor threeVD <;> ring

theorem cross_five (t u v d : F) :
    shiftFactor 1 4 t u v d + shiftFactor 4 1 t u v d =
      -(2*d*threeVD t u v * shiftedLinear t u v d) ∧
    shiftFactor 2 3 t u v d + shiftFactor 3 2 t u v d =
      d*threeVD t u v * shiftedLinear t u v d := by
  constructor <;> unfold shiftFactor crossFactor threeVD shiftedLinear <;> ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
