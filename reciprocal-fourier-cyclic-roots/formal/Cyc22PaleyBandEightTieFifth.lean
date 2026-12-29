module

public import Cyc22PaleyBandEightTieSquare
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

variable {h : Three} {n c : Panel}

theorem opposite_sums (hs : h.total = 0) (hd : Disjoint h.sites n.points)
    (hc : c.points = (h.sites ∪ n.points)ᶜ) : c.total = -n.total := by
  have hu : (∑ t : F, t) = 0 := by
    have ht : (∑ t : F, -t) = ∑ t : F, t := by
      refine Finset.sum_bij (fun t _ => -t) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ he => neg_injective he) ?_ (fun _ _ => rfl)
      exact fun t _ => ⟨-t,Finset.mem_univ _,neg_neg _⟩
    rw [Finset.sum_neg_distrib] at ht
    apply mul_left_cancel₀ (show (2:F) ≠ 0 by decide)
    linear_combination -ht
  have he := Finset.sum_add_sum_compl (h.sites ∪ n.points) (fun t => t)
  rw [Finset.sum_union hd,← hc,hu,h.sum,n.sum,c.sum] at he
  change h.total + n.total + c.total = 0 at he
  linear_combination he - hs

theorem fifth_degree (hs : h.total = 0) (hd : Disjoint h.sites n.points)
    (hc : c.points = (h.sites ∪ n.points)ᶜ) (h₀ : tide h n.points 0 = 0)
    (h₁ : tide h n.points 1 = 0) : (color h n c).natDegree = 5 := by
  have hn := no_three_zeros hs hd hc h₀ h₁
  have he : numerator h n =
      C (tide h n.points 2)*X + C (tide h n.points 3-n.total*tide h n.points 2) := by
    simp [numerator,poly2,h₁]
  have hl : (C (tide h n.points 2)*X).natDegree = 1 := by
    rw [natDegree_mul (C_ne_zero.mpr hn) X_ne_zero,natDegree_C,natDegree_X]
  rw [color_degree (interpolated hs hd hc h₀),he,
    natDegree_add_eq_left_of_natDegree_lt
      (by rw [natDegree_C,hl]; decide :
        (C (tide h n.points 3-n.total*tide h n.points 2)).natDegree <
          (C (tide h n.points 2)*X).natDegree),hl]

theorem sign_pair_at (hs : h.total = 0) (hd : Disjoint h.sites n.points)
    (hc : c.points = (h.sites ∪ n.points)ᶜ) (h₀ : tide h n.points 0 = 0)
    (h₁ : tide h n.points 1 = 0) :
    ∃ z e : F, SignPair h.sites n.points z e ∧
      color h n c = C e*(X-C z)^5 := by
  have s := interpolated hs hd hc h₀
  obtain ⟨z,hz,hf⟩ := s.factor hs (fifth_degree hs hd hc h₀ h₁)
  have hp := s.plus
  have hm := s.minus
  rw [hc] at hp
  rcases fifth_polynomial hf with he|he <;> rw [he] at hp hm
  · exact ⟨z,1,⟨hz,.inl rfl,fun t ht => by simpa using hp t ht,
      fun t ht => by simpa using hm t ht⟩,by rw [he,map_one,one_mul]⟩
  · exact ⟨z,-1,⟨hz,.inr rfl,fun t ht => by simpa using congrArg Neg.neg (hp t ht),
      fun t ht => by simpa using congrArg Neg.neg (hm t ht)⟩,by simp [he]⟩

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
