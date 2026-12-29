module

public import Cyc22PaleyBandEightTieCompletion
import Mathlib.Data.Finset.Card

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

variable {u v s : F}

private theorem pair_equal (q : C22ProjectiveRoot) (v s : F) :
    period q v s = period q v (5*s) ∧ period q v (-s) = period q v (7*s) := by
  have he : (5*s)^5 = s^5 := by rw [mul_pow,show (5:F)^5 = 1 by decide,one_mul]
  have hm : (7*s)^5 = (-s)^5 := by
    rw [mul_pow,show (7:F)^5 = -1 by decide]
    ring
  unfold period
  rw [he,hm]
  exact ⟨rfl,rfl⟩

theorem fill_exception (q : C22ProjectiveRoot) (hu : u ≠ 0) (hs : s ≠ 0) :
    Circuit q (exceptional s) (holes u (-u)) (removeFifth (-u)) := by
  have d := opposite_self hu
  obtain ⟨ha,hb,_,hd,_,_⟩ := exceptional_diff hs
  have hc : (holes u (-u)).card = ({s,5*s,-s} : Keys).card :=
    d.hole_size.trans (Finset.card_eq_three.mpr ⟨s,5*s,-s,ha,hb,hd,rfl⟩).symm
  obtain ⟨w,hw,hg⟩ := interpolate q hc (fun k => -period q (-u) k)
  let f : F → ℂ := fun k =>
    w 0 + w u*capWave q (k*u) + w (-u)*capWave q (k*(-u))
  have he (k : F) (hk : k ∈ ({s,5*s,-s} : Keys)) : f k = -period q (-u) k := by
    have ht := hg k hk
    rw [within_ft q hw] at ht
    rw [show f k = _ from (hole_value d q w k).symm]
    simpa only [mul_comm k] using ht
  have h₁ := he s (by simp)
  have h₂ := he (5*s) (by simp)
  have h₃ := he (-s) (by simp)
  obtain ⟨hp,hm⟩ := pair_equal q (-u) s
  have h₄ : f (7*s) = -period q (-u) (7*s) := by
    have hsum : 7*s+ -s=s+5*s := by ring
    have hlin : f s = f (5*s) := by rw [h₁,h₂,hp]
    have heq : f (7*s) = f (-s) := reflected_transfer q hu ha hsum w hlin
    rw [heq,h₃,hm]
  refine fill_down q d (exceptional_live hs) w ?_
  intro k hk
  rcases exceptional_mem.mp hk with rfl|rfl|rfl|rfl
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
