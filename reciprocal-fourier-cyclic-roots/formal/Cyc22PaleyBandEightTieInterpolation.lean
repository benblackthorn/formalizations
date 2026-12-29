module

public import Cyc22PaleyBandEightTieDerivative
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Operations

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

open Polynomial

open BandSeven.Parity

variable {h : Three} {n c : Panel} {G : F[X]}

/-- Polynomial taking opposite signs on two panels covering the complement of a triple. -/
structure Colors (h : Three) (n c : Panel) (G : F[X]) : Prop where
  cover : c.points = (h.sites ∪ n.points)ᶜ
  plus : ∀ t ∈ c.points, G.eval t = 1
  minus : ∀ t ∈ n.points, G.eval t = -1

theorem inverse_at (hs : h.total = 0) (hd : Disjoint h.sites n.points)
    (hc : c.points = (h.sites ∪ n.points)ᶜ) (h₀ : tide h n.points 0 = 0)
    {t : F} (ht : t ∈ n.points) :
    (numerator h n).eval t*(marker c.points).eval t = -1 := by
  have he := congrArg (fun D : F[X] => (derivative D).eval t) (joint_marker hd hc)
  change (derivative fieldPoly).eval t = _ at he
  rw [d_field] at he
  have hp : (marker h.sites).eval t = SevenFive.pulse h t := by rw [h.at_marker,hs,SevenFive.pulse]
  simp only [derivative_mul,eval_add,eval_mul,eval_neg,eval_one,
    (marker_at _ _).mpr ht,hp,mul_zero,zero_mul,zero_add,add_zero] at he
  rw [numerator_at h₀ ht]
  exact he.symm

/-- Sign polynomial formed from the numerator and the complementary marker. -/
@[expose] def color (h : Three) (n c : Panel) : F[X] :=
  1 + C 2*numerator h n*marker c.points

theorem interpolated (hs : h.total = 0) (hd : Disjoint h.sites n.points)
    (hc : c.points = (h.sites ∪ n.points)ᶜ) (h₀ : tide h n.points 0 = 0) :
    Colors h n c (color h n c) := by
  refine ⟨hc,?_,?_⟩
  · intro t ht
    rw [color,eval_add,eval_one,eval_mul,(marker_at _ _).mpr ht,mul_zero,add_zero]
  · intro t ht
    rw [color,eval_add,eval_one,eval_mul,eval_mul,eval_C]
    linear_combination 2*inverse_at hs hd hc h₀ ht

theorem color_degree (s : Colors h n c (color h n c)) :
    (color h n c).natDegree = (numerator h n).natDegree + 4 := by
  have hn : numerator h n ≠ 0 := by
    intro e
    have he := s.minus n.a ((n.mem n.a).mpr (.inl rfl))
    rw [color,e,mul_zero,zero_mul,add_zero,eval_one] at he
    exact (show (1:F) ≠ -1 by decide) he
  have h2 : (C 2 : F[X]) ≠ 0 := C_ne_zero.mpr (by decide)
  have hd : (C 2*numerator h n*marker c.points).natDegree =
      (numerator h n).natDegree + 4 := by
    rw [natDegree_mul (mul_ne_zero h2 hn) (marker_live _),natDegree_mul h2 hn,
      natDegree_C,zero_add,marker_card,c.card]
  rw [color,natDegree_add_eq_right_of_natDegree_lt
    (by rw [natDegree_one,hd]; omega :
      (1:F[X]).natDegree < (C 2*numerator h n*marker c.points).natDegree),hd]

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
