module

public import Cyc22DigitsLabelCentralFlatMarkedLabels
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable (q : C22ProjectiveRoot) {N : Keys} {u v y z : F}

theorem pulse_live (u : F) (hyz : y ≠ z) :
    live (offerMinor q u y z) = {y,z} := by
  refine Finset.Subset.antisymm ?_ ?_
  · exact fun x hx => twin_support q u y z 1 (-1) x (live_mem.mp hx)
  intro x hx
  rw [live_mem]
  rcases Finset.mem_insert.mp hx with he|he
  · subst x
    exact twin_first (v := -1) hyz one_ne_zero
  · rw [Finset.mem_singleton.mp he]
    intro h
    have hh := twin_signal q u z y z 1 (-1)
    change offerMinor q u y z z * capWave q (u*z) = _ at hh
    rw [h,zero_mul,ite_eq_right hyz,ite_eq_left rfl,zero_mul,zero_add] at hh
    norm_num at hh

/-- Fourier demand of the sum of the supplied and minor signals. -/
abbrev plusDemand (q : C22ProjectiveRoot) (u v y z : F) (N : Keys) (τ : ℂ) :=
  ft q (supply q v N (pulseAt q u y z) τ + offerMinor q u y z)

/-- Fourier demand of the difference of the supplied and minor signals. -/
abbrev minusDemand (q : C22ProjectiveRoot) (u v y z : F) (N : Keys) (τ : ℂ) :=
  ft q (supply q v N (pulseAt q u y z) τ - offerMinor q u y z)

theorem away_plus (m : Marks u v N) (hyz : y ≠ z) (τ : ℂ) {r : F} (hr : r ≠ v) :
    r ∈ live (plusDemand q u v y z N τ) ↔ r ∈ N := by
  rw [live_mem]
  have h := off_hole q N (pulseAt q u y z) τ hr
  by_cases hn : r ∈ N
  · have hp : pulseAt q u y z r ≠ 0 := fun e => m.un ((pulse_zero q u hyz r).mp e ▸ hn)
    rw [plusDemand,offerMinor,(h.1 hn).1]
    exact iff_of_true (mul_ne_zero (by norm_num : (22 : ℂ) ≠ 0) hp) hn
  · exact iff_of_false (fun he => he ((h.2 hn).1)) hn

theorem away_minus (hyz : y ≠ z) (τ : ℂ) {r : F} (hr : r ≠ v) :
    r ∈ live (minusDemand q u v y z N τ) ↔ r ∈ (dark u N)ᶜ := by
  rw [live_mem,Finset.mem_compl,dark,Finset.mem_insert]
  have h := off_hole q N (pulseAt q u y z) τ hr
  by_cases hn : r ∈ N
  · exact iff_of_false (fun he => he ((h.1 hn).2)) (fun he => he (.inr hn))
  · rw [minusDemand,offerMinor,(h.2 hn).2]
    have h₁ : (-22 : ℂ) ≠ 0 := by norm_num
    simp only [Ne,mul_eq_zero,h₁,false_or,pulse_zero q u hyz,hn,or_false]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
