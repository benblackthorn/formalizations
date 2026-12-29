module

public import Cyc22DigitsLabelCentralFlatQuadIntegralRows
import Mathlib.Algebra.BigOperators.Ring.Finset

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

variable {y t : Quartet} {A B : Signal} {u v r d : F} {N : Keys}
  {l m : Four ℤ} {z : Four ℂ}

/-- Positive column number obtained by adding one to the index. -/
abbrev col (i : Fin 3) := i.val + 1

theorem col_limit (i : Fin 3) : col i ≤ 3 := by unfold col; omega

/-- Signed sum of coefficient convolutions over field residues. -/
abbrev signedCell (u v : F) (N : Keys) (y t : Quartet) (l m : Four ℤ)
    (i j : Fin 3) : CoeffRow :=
  ∑ s : F, multiple (TripleJets.ink N s) (conv
    (focus t l (col i) (v-s)) (focus y m (col j) (s-u)))

/-- Grid of signed cells evaluated on two indexed families of words. -/
abbrev markedGrid (u v : F) (N : Keys) (y t : Quartet) (L M : TestRows) :
    Grid3 CoeffRow := fun i j => signedCell u v N y t (L i) (M j) i j

/-- Iterated convolution of three integer coefficient rows. -/
abbrev tally3 (x y z : CoeffRow) := conv x (conv y z)

/-- Alternating determinant sum using triple convolution as multiplication. -/
abbrev integralVolume (M : Grid3 CoeffRow) :=
  tally3 (M 0 0) (M 1 1) (M 2 2) - tally3 (M 0 0) (M 1 2) (M 2 1) -
  tally3 (M 0 1) (M 1 0) (M 2 2) + tally3 (M 0 1) (M 1 2) (M 2 0) +
  tally3 (M 0 2) (M 1 0) (M 2 1) - tally3 (M 0 2) (M 1 1) (M 2 0)

/-- Integer coefficient row obtained from the determinant of the marked grid. -/
abbrev auditWord (u v : F) (N : Keys) (y t : Quartet) (L M : TestRows) :=
  integralVolume (markedGrid u v N y t L M)

theorem signed_price (q : C22ProjectiveRoot) (u v : F) (N : Keys)
    {L M : TestRows} (hl : FilterRows t L) (hm : FilterRows y M) (i j : Fin 3) :
    priceAt q 1 (markedGrid u v N y t L M i j) =
      turn q ^ (col i) * turn q ^ (col j) * pressure q u v N y t L M i j := by
  simp only [markedGrid,signedCell,map_sum,price_multiple,price_conv,pressure,borderEntry,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [focus_price q (col_limit i) (hl i),focus_price q (col_limit j) (hm j),dye]
  ring

theorem pressure_price (q : C22ProjectiveRoot) (u v : F) (N : Keys)
    {L M : TestRows} (hl : FilterRows t L) (hm : FilterRows y M) :
    priceAt q 1 (auditWord u v N y t L M) =
      turn q ^ 12 * volume (pressure q u v N y t L M) := by
  simp only [auditWord,integralVolume,map_add,map_sub,tally3,price_conv,
    signed_price q u v N hl hm,volume,br,
    show col 0 = 1 by rfl,show col 1 = 2 by rfl,show col 2 = 3 by rfl]
  ring

theorem four_jets (h : NoPressure q u v N y t)
    {L M : TestRows} (hl : FilterRows t L) (hm : FilterRows y M) (hn : n ≤ 3) :
    jet (auditWord u v N y t L M) n = 0 := by
  apply jet_annul (q := q) _ (by omega)
  rw [pressure_price q u v N hl hm,h hl.flat hm.flat,mul_zero]

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
