module

public import Cyc22PaleyBandSevenSingleBetaGap
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

namespace Reciprocal

variable {s : F} {i : Index}

theorem gap_circuit (q : C22ProjectiveRoot) (hs : s ≠ 0) :
    Circuit q (orbit s) (panel .gap).points centralThree := by
  obtain ⟨A,ha,h₀⟩ := initial_exists q hs
  have hv : A ≠ 0 :=
    live_read (q := q) (t := 0) (by rw [h₀.1]; exact one_ne_zero)
  have hz : Zeros (panel .gap).points (ft q A) := by
    intro x hx
    obtain ⟨_,h₁,hn,h₂,hm⟩ := h₀
    rcases (gap_mem x).mp hx with rfl|rfl|rfl|rfl
    · exact hm
    · exact hn
    · exact h₁
    · exact h₂
  have hc : (orbit s).card = (panel .gap).points.card + 1 := by
    rw [orbit_size hs,(panel .gap).card]
  exact (circuit_iff hc ha hz hv).mpr (central_zero q hs ha h₀)

theorem gap_carrier (hs : s ≠ 0) (hi : frameType i = .gap) :
    Carrier i (orbit s) centralThree := by
  refine ⟨orbit_size hs,orbit_ne_zero s hs,.inr ?_,?_⟩
  · exact Finset.card_eq_three.mpr ⟨0,5,-5,by decide,by decide,by decide,rfl⟩
  · rw [holes,hi]
    refine Finset.disjoint_left.mpr fun x hx hn => ?_
    simp only [centralThree,Finset.mem_insert,Finset.mem_singleton] at hn
    rw [gap_mem] at hx
    rcases hn with rfl|rfl|rfl <;> revert hx <;> decide

theorem not_half (hs : s ≠ 0) : ¬ Half (orbit s) := by
  intro h
  exact hs ((orbit_sum hs).symm.trans (half_total h (orbit_size hs)))

theorem orbit_distinct {t : F} (hs : s ≠ 0) (ht : t ≠ 0)
    (he : orbit s = orbit t) : s = t := by
  rw [← orbit_sum hs,he,orbit_sum ht]

end Reciprocal

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
