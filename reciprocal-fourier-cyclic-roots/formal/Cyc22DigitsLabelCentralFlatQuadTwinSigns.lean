module

public import Cyc22DigitsLabelCentralFlatQuadSmallSigns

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

/-- Row correction using the restricted sum with shifted first exponent. -/
abbrev briefT (N : Keys) (n : ℕ) (v : TripleJets.Labels) : Grid3 F :=
  fun i j => v i * tight N (col i+n) (col j)

/-- Column correction using the restricted sum with shifted second exponent. -/
abbrev briefY (N : Keys) (n : ℕ) (v : TripleJets.Labels) : Grid3 F :=
  fun i j => v j * tight N (col i) (col j+n)

theorem rateT_eq (N : Keys) (v : TripleJets.Labels) (hn : n ≤ 3) :
    rateT N n v = slide (basis N) (briefT N n v) := by
  rw [rateT,basis_eq]
  apply congrArg (slide (basis N))
  funext i j
  have ha := col_limit i
  have hb := col_limit j
  rw [alongT,briefT,wedge_tight N (i := col i+n) (j := col j) (by omega)]

theorem rateY_eq (N : Keys) (v : TripleJets.Labels) (hn : n ≤ 3) :
    rateY N n v = slide (basis N) (briefY N n v) := by
  rw [rateY,basis_eq]
  apply congrArg (slide (basis N))
  funext i j
  have ha := col_limit i
  have hb := col_limit j
  rw [alongY,briefY,wedge_tight N (i := col i) (j := col j+n) (by omega)]

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
