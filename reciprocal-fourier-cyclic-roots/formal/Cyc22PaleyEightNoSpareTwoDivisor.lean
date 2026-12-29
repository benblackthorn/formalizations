module

public import Cyc22PaleyEightNoSpareTwoCross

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

/-- Quadratic vanishing at the two opposite poles. -/
abbrev pole (h z : F) := (z+h)*(z-h)
/-- Four-point Vandermonde product with two prescribed poles. -/
abbrev span (h a b : F) := (h- -h)*pole h a*pole h b*(b-a)
/-- Vandermonde factor common to the products of two four-site determinants. -/
abbrev commonVand (h a b c t : F) :=
  (h- -h)^2 * pole h a * pole h b * pole h c * pole h t
/-- Product of the two directed gaps in a pairing. -/
abbrev weightAt :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.spacing

theorem pair_mass (h a b : F) : mass (pairWord h a b) = a+b := by
  rw [mass,Fin.sum_univ_four]
  change -h+h+a+b = _
  ring

theorem pair_vand (h a b : F) : vand (pairWord h a b) = span h a b := by
  change (h- -h)*(a- -h)*(b- -h)*(a-h)*(b-h)*(b-a) = _
  unfold span pole
  ring

theorem scalar_split (h a b c t : F) :
    span h a b * span h c t = commonVand h a b c t * weightAt a b c t := by
  unfold span commonVand weightAt
  ring

theorem rotate (h a b c t : F) : commonVand h b c a t = commonVand h a b c t := by
  unfold commonVand
  ring

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal} {h a b c t : F}

theorem pole_ne {v : F} (e : v ∉ ({-h,h} : Keys)) : pole h v ≠ 0 := by
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at e
  rw [pole,← sub_neg_eq_add]
  exact mul_ne_zero (sub_ne_zero.mpr e.1) (sub_ne_zero.mpr e.2)

theorem Fixed.divisor (f : Fixed q X Y C D A B h)
    (k : t ∈ D \ C) (p : a ∈ C \ D) (r : b ∈ C \ D) (s : c ∈ C \ D) :
    commonVand h a b c t ≠ 0 := by
  have u {z : F} (x : z ∈ C \ D) : pole h z ≠ 0 := by
    apply pole_ne
    rw [← f.pair]
    exact fun g => (Finset.mem_sdiff.mp x).2 (Finset.mem_inter.mp g).2
  have v : pole h t ≠ 0 := by
    apply pole_ne
    rw [← f.pair]
    exact fun g => (Finset.mem_sdiff.mp k).2 (Finset.mem_inter.mp g).1
  have w : h- -h ≠ 0 := by
    rw [sub_neg_eq_add,← two_mul]
    exact mul_ne_zero (by decide) f.unit
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero 2 w) (u p)) (u r)) (u s)) v

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
