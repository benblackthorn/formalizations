module

public import Cyc22DigitsLabelCentralFlatQuadIncrement

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {y t : Quartet} {A B : Signal} {u v r d : F} {N : Keys}
  {l m : Four ℤ} {z : Four ℂ}

theorem cost (h : Tested q y t N) : volume (initial N) = 0 := by
  have hv : jet (integralVolume (block N y t)) 0 = 0 :=
    enter_jet h (by decide : 0 ≤ 3)
  rw [volume_start,entry_zero q h.1 h.2.1] at hv
  exact hv

theorem mean_rate (h : Tested q y t N) :
    first4 t * rateT N 1 tilt + first4 y * rateY N 1 tilt = 0 := by
  have hv : jet (integralVolume (block N y t)) 1 = 0 :=
    enter_jet h (by decide : 1 ≤ 3)
  rw [volume_next (n := 1) _ (by decide) (by decide) (fun hh => (lt_irrefl _ hh).elim),
    entry_zero q h.1 h.2.1,entry_linear q h.1 h.2.1,rate_slide] at hv
  exact hv

theorem radius_rate (h : Tested q y t N) (h₁ : first4 y = 0) (h₂ : first4 t = 0) :
    second4 t * rateT N 2 tilt2 + second4 y * rateY N 2 tilt2 = 0 := by
  have hv : jet (integralVolume (block N y t)) 2 = 0 :=
    enter_jet h (by decide : 2 ≤ 3)
  have hc := entry_quiet q h.1 h.2.1 N h₁ h₂
  rw [volume_next (n := 2) _ (by decide) (by decide) (fun _ => hc),
    entry_zero q h.1 h.2.1,entry_two q h.1 h.2.1 N h₁ h₂,rate_slide] at hv
  exact hv

theorem cubic_rate (h : Tested q y t N) (h₁ : first4 y = 0) (h₂ : first4 t = 0) :
    third4 t * rateT N 3 tilt3 + third4 y * rateY N 3 tilt3 = 0 := by
  have hv : jet (integralVolume (block N y t)) 3 = 0 :=
    enter_jet h (by decide : 3 ≤ 3)
  have hc := entry_quiet q h.1 h.2.1 N h₁ h₂
  rw [volume_next (n := 3) _ (by decide) (by decide) (fun _ => hc),
    entry_zero q h.1 h.2.1,entry_three q h.1 h.2.1 N h₁ h₂,rate_slide] at hv
  exact hv

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
