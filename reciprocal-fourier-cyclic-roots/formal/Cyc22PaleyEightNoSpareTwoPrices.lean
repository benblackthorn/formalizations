module

import Cyc22DigitsLabelCentralFlatQuadSevenAlong
public import Cyc22PaleyEightNoSpareTwoPair

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace TwoCut

open FiveCut FourCut

/-- Sum of the three weighted packet products in cyclic order. -/
abbrev cyclic (x y : Quartet) (h a b c t : F) :=
  single x y h a b c t + single x y h b c a t + single x y h c a b t

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
  {x y : Quartet} {h a b c t : F}

theorem encode_sum (q : C22ProjectiveRoot) (i : Separated x) (j : Separated y)
    (h a b c t : F) :
    Enc q (unitPrice q x y * sumAt q x y h a b c t)
      (Polynomial.C (commonVand h a b c t) * cyclic x y h a b c t) := by
  have s := encode_term q i j h a b c t
  have u := encode_term q i j h b c a t
  have v := encode_term q i j h c a b t
  rw [rotate h a b c t] at u
  rw [rotate h b c a t,rotate h a b c t] at v
  rw [sumAt,cyclic,mul_add,mul_add,mul_add,mul_add]
  exact (s.add u).add v

/-- Coefficient comparison after cancelling the nonzero common
Vandermonde factors and keeping the signed pairwise differences. -/
abbrev Balance (x y : Quartet) (h a b c t : F) :=
  ∀ n, n ≤ 6 → (cyclic x y h a b c t).coeff n = (cyclic y x h a b c t).coeff n

theorem Fixed.balance (f : Fixed q X Y C D A B h)
    (hx : Separated x) (hy : Separated y) (i : positions x = X) (j : positions y = Y)
    (k : t ∈ D \ C) (p : a ∈ C \ D) (r : b ∈ C \ D) (s : c ∈ C \ D) :
    Balance x y h a b c t := by
  have l := encode_sum q hx hy h a b c t
  have w := encode_sum q hy hx h a b c t
  have e : unitPrice q x y = unitPrice q y x := mul_comm _ _
  rw [e,f.signed_cross i j k p r s] at l
  intro n hn
  have z := l.compare w hn
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_C_mul] at z
  exact mul_left_cancel₀ (f.divisor k p r s) z

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
