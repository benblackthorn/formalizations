module

public import Cyc22DigitsLabelCentralFlatQuadCloudLifting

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

/-- Three differences of unit coordinate words against the distinguished site. -/
abbrev bars : TestRows := ![(-1,![1,0,0]),(-1,![0,1,0]),(-1,![0,0,1])]

theorem bars_flat : FlatRows bars := by
  intro i
  fin_cases i <;> decide

/-- Difference of the two point masses at scaled edge endpoints. -/
abbrev edgeRow (y : Quartet) (i : Fin 3) (s : F) :=
  spot (s*y.2 i) - spot (s*y.1)

/-- Signed convolution sum of the two edge rows. -/
abbrev edgeCell (y t : Quartet) (N : Keys) (i j : Fin 3) :=
  ∑ s : F, multiple (TripleJets.ink N s) (conv (edgeRow t i (1-s)) (edgeRow y j (s+1)))

/-- Integer determinant of the matrix of edge convolutions. -/
abbrev edgeVolume (y t : Quartet) (N : Keys) :=
  integralVolume (edgeCell y t N)

theorem edge_read (q : C22ProjectiveRoot) (a : F) (y : Quartet) (i : Fin 3) (s : F) :
    priceAt q a (edgeRow y i s) = evaluate4 q (shift4 0 a y) (bars i) s := by
  have he (x : F) : a*(s*x) = s*(0+a*x) := by ring
  rw [edgeRow,priceAt,map_sub,pair_spot,pair_spot,he,he]
  fin_cases i <;>
    simp [evaluate4,wave4,wave,embed3,act,bars,changeThree,changeKey] <;> ring

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.TripleJets
  renaming product_price → fixed_character

theorem cell_read (q : C22ProjectiveRoot) (a : F) (y t : Quartet) (N : Keys)
    (i j : Fin 3) :
    priceAt q a (edgeCell y t N i j) =
      pressure q (-1) 1 N (shift4 0 a y) (shift4 0 a t) bars bars i j := by
  have he (n : ℤ) (x : CoeffRow) :
      priceAt q a (multiple n x) = n * priceAt q a x := multiple_at _ _ _
  simp only [edgeCell,map_sum,he,fixed_character,edge_read,pressure,borderEntry,
    sub_neg_eq_add,dye,mul_assoc]

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
