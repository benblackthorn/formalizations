module

import Cyc22BandEightConstantRowsShore
public import Cyc22PaleyBandEightFifthSkewCircuit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  renaming different → apart_neg

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

variable {q : C22ProjectiveRoot} {K H N : Keys} {x d : F}

theorem paired_sum_zero (hx : x ≠ 0) : (∑ k ∈ paired x, k) = 0 := by
  have h₁ : x ≠ 3*x := by simpa using scaled_ne hx (by decide : (1:F) ≠ 3)
  have h₂ : x ≠ -(3*x) := by simpa using scaled_ne hx (by decide : (1:F) ≠ -3)
  have h₃ : -x ≠ 3*x := by simpa using scaled_ne hx (by decide : (-1:F) ≠ 3)
  have h₄ := apart_neg (mul_ne_zero (show (3:F) ≠ 0 by decide) hx)
  have ha : x ∉ ({-x,3*x,-(3*x)} : Keys) := by simp [apart_neg hx,h₁,h₂]
  have hb : -x ∉ ({3*x,-(3*x)} : Keys) := by simp [h₃,h₁]
  have hc : 3*x ∉ ({-(3*x)} : Keys) := by simp [h₄]
  rw [paired,Finset.sum_insert ha,Finset.sum_insert hb,
    Finset.sum_insert hc,Finset.sum_singleton]
  ring

theorem skew_supply (q : C22ProjectiveRoot) (z : F) (hx : x ≠ 0) (hd : d ≠ 0) :
    Sides (paired x) (move z (hollow d)) (move z (ink d)) ∧
      Circuit q (paired x) (move z (hollow d)) (move z (ink d)) := by
  have h := skew_sides hx hd
  exact ⟨⟨h.four,h.nz,by rw [move_card,h.three],by rw [move_card,h.minus],
    move_apart h.apart⟩,(translate_iff q z).mpr (skew_circuit q hx hd)⟩

theorem centered_original {T : Masks} : T ∈ centered q ↔
    ∃ y b c z x d, x ≠ 0 ∧ d ≠ 0 ∧
      T = labels y b c (paired x) (move z (hollow d)) (move z (ink d)) := by
  rw [centered_iff]
  constructor
  · rintro ⟨y,b,c,K,H,N,he,s,g,hz⟩
    obtain ⟨z,x,d,hx,hd,rfl,rfl,rfl⟩ := skew_necessary s g hz
    exact ⟨y,b,c,z,x,d,hx,hd,he⟩
  · rintro ⟨y,b,c,z,x,d,hx,hd,rfl⟩
    obtain ⟨s,g⟩ := skew_supply q z hx hd
    exact ⟨y,b,c,_,_,_,rfl,s,g,paired_sum_zero hx⟩

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
