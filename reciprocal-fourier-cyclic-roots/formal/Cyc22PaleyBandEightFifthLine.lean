module

import Cyc22BandEightConstantRowsShore
public import Cyc22SevenLayers
public import Cyc22PaleyBandEightFifthSine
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

variable {x : F}

/-- Signal supported at one residue with a specified amplitude. -/
@[expose] def spike :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.solo

/-- Combination of spikes on the two pairs of signed residues. -/
@[expose] def fourLine (x : F) (a b : ℂ) : Signal := fun k =>
  spike (3*x) 1 k - spike (-(3*x)) 1 k - spike x a k + spike (-x) b k

theorem line_within (x : F) (a b : ℂ) : Within (paired x) (fourLine x a b) := by
  intro k hk
  by_contra hn
  rw [paired_mem] at hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ : k ≠ x ∧ k ≠ -x ∧ k ≠ 3*x ∧ k ≠ -(3*x) := by
    simpa only [not_or] using hn
  apply hk
  simp [fourLine,spike,SevenOne.solo,h₁,h₂,h₃,h₄]

theorem line_live (hx : x ≠ 0) (a b : ℂ) : fourLine x a b ≠ 0 := by
  have h₀ : 3*x ≠ -(3*x) := apart_neg (mul_ne_zero (by decide) hx)
  have h₁ : 3*x ≠ x := by simpa using scaled_ne hx (by decide : (3:F) ≠ 1)
  have h₂ : 3*x ≠ -x := by simpa using scaled_ne hx (by decide : (3:F) ≠ -1)
  intro h
  have ht := congrFun h (3*x)
  simp [fourLine,spike,SevenOne.solo,h₀,h₁,h₂] at ht

theorem spike_sum (q : C22ProjectiveRoot) {K : Keys} {i : F}
    (hi : i ∈ K) (a : ℂ) (t : F) :
    (∑ k ∈ K, spike i a k * capWave q (t*k)) = a * capWave q (t*i) := by
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [spike,SevenOne.solo]
  · exact fun k _ hk => by simp [spike,SevenOne.solo,hk]

theorem line_ft (q : C22ProjectiveRoot) (x t : F) (a b : ℂ) :
    ft q (fourLine x a b) t = oddPart q x (3*t) -
      a*capWave q (t*x) + b*capWave q (t*(-x)) := by
  rw [within_ft q (line_within x a b)]
  simp only [fourLine,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [spike_sum q (show 3*x ∈ paired x from paired_mem.mpr (.inr (.inr (.inl rfl)))),
    spike_sum q (show -(3*x) ∈ paired x from paired_mem.mpr (.inr (.inr (.inr rfl)))),
    spike_sum q (show x ∈ paired x from paired_mem.mpr (.inl rfl)),
    spike_sum q (show -x ∈ paired x from paired_mem.mpr (.inr (.inl rfl))),
    one_mul,one_mul,oddPart,show t*(3*x)=3*t*x by ring,show t*(-(3*x))=3*t*(-x) by ring]

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
