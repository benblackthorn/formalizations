module

public import Cyc22PaleyEightNoSpareTwoPivot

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

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal} {x y : Quartet}
  {h t a b c : F}

theorem Fixed.both_pivots (f : Fixed q X Y C D A B h)
    (i : positions x = X) (j : positions y = Y)
    (k : t ∈ D \ C) (p : a ∈ C \ D) (r : b ∈ C \ D) :
    ft q A t * detAt q x h a b =
        ft q A b * detAt q x h a t - ft q A a * detAt q x h b t ∧
    ft q A t * detAt q y h a b =
        -ft q A b * detAt q y h a t - -ft q A a * detAt q y h b t := by
  obtain ⟨⟨l,u⟩,⟨v,w⟩⟩ := f.pair_zero
  obtain ⟨n,e⟩ := f.toActive.exceptional k
  refine ⟨pair_pivot i f.x f.w.left l v n a b,?_⟩
  have g := pair_pivot j f.y f.w.right u w (show ft q B t ≠ 0 by rwa [e]) a b
  rwa [e,f.toActive.positive_key p,f.toActive.positive_key r] at g

/-- Cyclic sum of products of two appended-pair determinants. -/
abbrev sumAt (q : C22ProjectiveRoot) (x y : Quartet) (h a b c t : F) :=
  detAt q x h a b * detAt q y h c t + detAt q x h b c * detAt q y h a t +
    detAt q x h c a * detAt q y h b t

/-- Expanding on the common signed transform pivot cancels all six
products. The exceptional minus sign gives equality of the two cyclic
sums, not their negative. -/
theorem Fixed.signed_cross (f : Fixed q X Y C D A B h)
    (i : positions x = X) (j : positions y = Y)
    (k : t ∈ D \ C) (p : a ∈ C \ D) (r : b ∈ C \ D) (s : c ∈ C \ D) :
    sumAt q x y h a b c t = sumAt q y x h a b c t := by
  obtain ⟨a₁,a₂⟩ := f.both_pivots i j k p r
  obtain ⟨b₁,b₂⟩ := f.both_pivots i j k r s
  obtain ⟨c₁,c₂⟩ := f.both_pivots i j k s p
  apply mul_left_cancel₀ (f.toActive.exceptional k).1
  unfold sumAt
  linear_combination
    detAt q y h c t * a₁ + detAt q y h a t * b₁ + detAt q y h b t * c₁ -
    detAt q x h c t * a₂ - detAt q x h a t * b₂ - detAt q x h b t * c₂

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
