module

public import Cyc22DigitsLabelCentralFlatQuadLinearPrice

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

/-- Sum of brackets with one row at a time replaced by the perturbation. -/
abbrev slide (M D : Grid3 F) :=
  br (D 0) (M 1) (M 2) + br (M 0) (D 1) (M 2) + br (M 0) (M 1) (D 2)

theorem volume_next (M : Grid3 CoeffRow) (hn : 0 < n) (hk : n ≤ 3)
    (hc : 1 < n → atJet M 1 = 0) :
    jet (integralVolume M) n = slide (atJet M 0) (atJet M n) := by
  have hi (i j : Fin 3) (h : 1 < n) : jet (M i j) 1 = 0 :=
    congrFun (congrFun (hc h) i) j
  have hs (i j k : Fin 3) :
      jet (tally3 (M 0 i) (M 1 j) (M 2 k)) n =
        delta (jet (M 0 i) 0) (jet (M 1 j) 0) (jet (M 2 k) 0)
          (jet (M 0 i) n) (jet (M 1 j) n) (jet (M 2 k) n) :=
    tally_next _ _ _ hn hk (hi 0 i) (hi 1 j) (hi 2 k)
  simp only [integralVolume,jet_add,jet_sub,hs,slide,br,delta,atJet]
  ring

theorem slide_linear (M X Y : Grid3 F) (a b : F) :
    slide M (fun i j => a * X i j + b * Y i j) = a * slide M X + b * slide M Y := by
  unfold slide br
  ring

/-- First variation of the initial determinant along the row perturbation. -/
abbrev rateT (N : Keys) (k : ℕ) (v : TripleJets.Labels) := slide (initial N) (alongT N k v)

/-- First variation of the initial determinant along the column perturbation. -/
abbrev rateY (N : Keys) (k : ℕ) (v : TripleJets.Labels) := slide (initial N) (alongY N k v)

theorem rate_slide (N : Keys) (k : ℕ) (v : TripleJets.Labels) (a b : F) :
    slide (initial N) (direction N k v a b) = a * rateT N k v + b * rateY N k v :=
  slide_linear (initial N) (alongT N k v) (alongY N k v) a b

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
