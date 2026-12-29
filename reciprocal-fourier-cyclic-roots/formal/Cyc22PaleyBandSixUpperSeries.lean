module

public import Cyc22PaleyBandSixUpperScale
public import Cyc22PaleyBandSixUpperCentres
public import Cyc22IntegralConvolution
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

variable {M L P N : Keys}

/-- Signed divisibility conditions on two weighted bundles of dual rows. -/
structure SignedBundle (u : IntegralDual M) (v : IntegralDual L) (P N : Keys)
    (a b : Weights) : Prop where
  plus : ∀ x ∈ P, Ten (bundle u a x + bundle v b x)
  minus : ∀ x ∈ N, Ten (bundle u a x - bundle v b x)

/-- Polynomial weight sequence starting with four supplied terms. -/
@[expose] def fourTerms (a b c : Jet) : Weights
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => 1
  | _ => 0

/-- Polynomial weight sequence starting with two supplied terms. -/
@[expose] def twoTerms (a b : Jet) : Weights
  | 0 => a
  | 1 => b
  | _ => 0

/-- Polynomial weight sequence starting with five supplied terms. -/
@[expose] def fiveTerms (a b c d e : Jet) : Weights
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => 0

theorem four_series (hm : M.card = 4) (h : H4 M P N) (u : IntegralDual M)
    (v : IntegralDual ({1,-1} : Keys)) :
    ∃ a b : Weights, a 3 = 1 ∧ SignedBundle u v P N a b := by
  obtain ⟨_,_,_,_,_,_,w⟩ := h u v
  obtain ⟨a,b,c,d,e,t⟩ := monic_four w
  have hl : ({1,-1} : Keys).card = 2 := by decide
  refine ⟨fourTerms a b c,twoTerms d e,rfl,?_,?_⟩
  · intro x hx
    simp only [bundle,hm,hl,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      fourTerms,twoTerms]
    exact transport (t.plus x hx) (by ring)
  · intro x hx
    simp only [bundle,hm,hl,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      fourTerms,twoTerms]
    exact transport (t.minus x hx) (by ring)

theorem five_series (hm : M.card = 5) (h : H5 M P N) (u : IntegralDual M)
    (v : IntegralDual ({0} : Keys)) :
    ∃ a b : Weights, b 0 = 1 ∧ SignedBundle u v P N a b := by
  obtain ⟨_,_,_,_,_,_,w⟩ := h u v
  obtain ⟨a,b,c,d,e,t⟩ := monic_five w
  refine ⟨fiveTerms a b c d e,fun _ => 1,rfl,?_,?_⟩
  · intro x hx
    simp only [bundle,hm,Finset.card_singleton,Finset.sum_range_succ,
      Finset.sum_range_zero,zero_add,fiveTerms]
    exact t.plus x hx
  · intro x hx
    simp only [bundle,hm,Finset.card_singleton,Finset.sum_range_succ,
      Finset.sum_range_zero,zero_add,fiveTerms]
    exact t.minus x hx

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
