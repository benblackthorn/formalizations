module

public import Cyc22PaleyEightNoSpareThreeFootprint

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount → band

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed
  renaming affine_inj → scale_injective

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

namespace ThreeCut

open FiveCut FourCut

open SevenOne.Balanced

/-- A nonzero label with its triple present, unique on this layer. -/
structure Pin (S : Keys) (r : F) : Prop where
  ne : r ≠ 0
  key : r ∈ S
  mate : 3*r ∈ S
  alone : ∀ t ∈ S, 3*t ∈ S → t = r

theorem row_pin : Pin R 3 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro t h
  simp only [R,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem short_pin : Pin T (-1) := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro t h
  simp only [T,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> decide

theorem sum_band (y : F) {k : F} (h : k ≠ 0) (S : Keys) :
    tot (band y k S) = S.card*y+k*tot S := by
  unfold tot Seven.Low.total
  rw [band,Finset.sum_image (scale_injective y h).injOn,
    Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]

theorem Pin.read {S : Keys} {r y k z l : F} (p : Pin S r)
    (s : tot S = 0) (n : (S.card : F) ≠ 0) (h : k ≠ 0) (g : l ≠ 0)
    (e : band y k S = band z l S) : y = z ∧ k = l := by
  have u := congrArg tot e
  rw [sum_band y h,sum_band z g,s,mul_zero,mul_zero,add_zero,add_zero] at u
  have w := mul_left_cancel₀ n u
  subst z
  refine ⟨rfl,?_⟩
  have get {a : F} (ha : a ∈ S) : ∃ b ∈ S, k*a = l*b := by
    have r : y+k*a ∈ band y l S := by
      rw [← e]
      exact band_mem.mpr ⟨a,ha,rfl⟩
    obtain ⟨b,hb,f⟩ := band_mem.mp r
    exact ⟨b,hb,(add_left_cancel f).symm⟩
  obtain ⟨a,ha,i⟩ := get p.key
  obtain ⟨b,hb,j⟩ := get p.mate
  have v : 3*a = b := by
    apply mul_left_cancel₀ g
    linear_combination j - 3*i
  have t := p.alone a ha (by rw [v]; exact hb)
  rw [t] at i
  exact mul_right_cancel₀ p.ne i

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
