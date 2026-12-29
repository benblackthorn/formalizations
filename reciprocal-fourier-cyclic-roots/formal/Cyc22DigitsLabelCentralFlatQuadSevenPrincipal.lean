module

public import Cyc22DigitsLabelCentralFlatQuadSevenReducedGrid

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

variable {K : Type} [CommRing K]

/-- The specified minor in the indicated row and column order. -/
abbrev three (M : Grid K) (a b c i j k : Fin 4) :=
  M a i*M b j*M c k - M a i*M b k*M c j -
  M a j*M b i*M c k + M a j*M b k*M c i +
  M a k*M b i*M c j - M a k*M b j*M c i

/-- Principal two-by-two minor at the selected indices. -/
abbrev two (M : Grid K) (a b : Fin 4) := M a a*M b b - M a b*M b a

theorem laplace (M : Grid K) :
    M.det =
      M 0 0 * three M 1 2 3 1 2 3 - M 1 0 * three M 0 2 3 1 2 3 +
      M 2 0 * three M 0 1 3 1 2 3 - M 3 0 * three M 0 1 2 1 2 3 := by
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  change (-1:K)^0*M 0 0 * three M 1 2 3 1 2 3 +
    (-1:K)^1*M 1 0 * three M 0 2 3 1 2 3 +
    (-1:K)^2*M 2 0 * three M 0 1 3 1 2 3 +
    (-1:K)^3*M 3 0 * three M 0 1 2 1 2 3 = _
  ring

/-- Trace of a four-by-four matrix. -/
abbrev singles (M : Grid K) := M 0 0 + M 1 1 + M 2 2 + M 3 3

/-- Sum of principal two-by-two minors except the first pair. -/
abbrev pairs (M : Grid K) :=
  two M 0 2 + two M 0 3 + two M 1 2 + two M 1 3 + two M 2 3

/-- Remaining minor terms including the initial principal pair and larger minors. -/
abbrev remainder (M : Grid K) :=
  two M 0 1 + three M 0 1 2 0 1 2 + three M 0 1 3 0 1 3 +
  three M 0 2 3 0 2 3 + three M 1 2 3 1 2 3 + M.det

set_option maxHeartbeats 900000 in
/-- The pair 0,1 is left in the remainder, since the two relevant
column orders add to seven. This identity is over any commutative ring. -/
theorem principal (M : Grid K) :
    ((1 : Grid K) + M).det = 1 + singles M + pairs M + remainder M := by
  rw [laplace,remainder,laplace]
  simp (disch := decide) only [singles,pairs,two,three,Matrix.add_apply,
    Matrix.one_apply,ite_eq_left,ite_eq_right]
  ring

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
