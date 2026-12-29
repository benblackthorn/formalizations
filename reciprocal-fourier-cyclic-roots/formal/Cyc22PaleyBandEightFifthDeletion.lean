module

public import Cyc22PaleyBandEightFifthMotion
import Mathlib.Data.Finset.Card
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

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

/-- Fifth-power level of a residue with that residue removed. -/
@[expose] def removeFifth (v : F) : Keys := (layer5 (v^5)).erase v

variable {K : Keys} {v k : F}

theorem gap_mem : k ∈ removeFifth v ↔ k^5 = v^5 ∧ k ≠ v := by
  rw [removeFifth,Finset.mem_erase,mem_layer5,and_comm]

theorem gap_exact (h : Punctured K v) : K = removeFifth v :=
  Finset.ext fun _ => (h.2 _).trans gap_mem.symm

theorem gap_card (hv : v ≠ 0) : (removeFifth v).card = 4 := by
  rw [removeFifth,Finset.card_erase_of_mem (mem_layer5.mpr rfl),layer5_card (fifth_sign _ hv)]

theorem gap_live (hv : v ≠ 0) : 0 ∉ removeFifth v :=
  fun h => outside (fifth_sign _ hv) (Finset.mem_erase.mp h).2

theorem gap_sum (hv : v ≠ 0) : (∑ k ∈ removeFifth v, k) = -v := by
  have hm : v ∈ layer5 (v^5) := mem_layer5.mpr rfl
  have h := Finset.add_sum_erase (layer5 (v^5)) (fun k => k) hm
  rw [sum5 (fifth_sign _ hv)] at h
  unfold removeFifth
  linear_combination h

theorem gap_inj {u : F} (hv : v ≠ 0) (hu : u ≠ 0) (h : removeFifth v = removeFifth u) : v = u := by
  have he := gap_sum hv
  rw [h,gap_sum hu] at he
  exact neg_injective he.symm

theorem gap_noncentered (hv : v ≠ 0) : (∑ k ∈ removeFifth v, k) ≠ 0 := by
  rw [gap_sum hv]
  exact neg_ne_zero.mpr hv

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
