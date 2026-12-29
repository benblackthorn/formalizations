module

public import Cyc22DigitsLabelCentralFlatBucketCut
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem origin_ruler (i : F) : ruler 0 1 i = i := by
  rw [ruler,C22Digits.Center.localKey,sub_zero,sub_zero,div_one]

theorem origin_chart (C : Keys) : chart 1 0 C = C := by
  ext r
  simp only [chart,Finset.mem_image,origin_ruler]
  simp

/-- Existence of two sites satisfying the collision relation. -/
abbrev HasPair (C : Keys) : Prop := ∃ s t, Collision C s t

variable {C : Keys} {s t : F}

/-- Use the physical simultaneous complement to transport only
the existence of a pair. Its support must be recomputed. -/
theorem Collision.reflect (h : Collision C s t) (q : C22ProjectiveRoot) :
    Collision (reflected C) (ruler s t 0) (ruler s t 1) := by
  have hm :
      (pairedRow true {s,t} {0,1},markedColumn true 1 0 C) ∈ sectorMasks q 1 := by
    rw [coefficient_gate q true true h.band h.apart zero_ne_one,origin_chart,origin_ruler,
      origin_ruler]
    exact h.equal
  have he := complement_stencil h.band h.apart zero_ne_one hm
  rw [origin_chart] at he
  exact ⟨reflect_band h.band,(ruler_inj h.apart).ne zero_ne_one,he⟩

theorem reflected_pair (q : C22ProjectiveRoot) (C : Keys) :
    HasPair (reflected C) ↔ HasPair C := by
  have h (A : Keys) : HasPair A → HasPair (reflected A) := by
    rintro ⟨s,t,ht⟩
    exact ⟨_,_,ht.reflect q⟩
  refine ⟨fun e => ?_,h C⟩
  have ht := h _ e
  rw [reflected_twice] at ht
  exact ht

theorem reflected_turn (C : Keys) : turn (reflected C) = baseSum C - turn C := by
  have h (a : F) : chargeAt (1-a)*(1-a) = chargeAt a - chargeAt a*a := by
    unfold chargeAt
    ring
  rw [turn,reflected,Finset.sum_image reflected_inj.injOn]
  simp only [h,Finset.sum_sub_distrib,baseSum,turn]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
