module

public import Cyc22PaleyBandEightTiePaired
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

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

variable {u v s : F} {K : Keys}

/-- Wave sum over the fifth-power level of a product. -/
@[expose] def period (q : C22ProjectiveRoot) (v k : F) :=
  ∑ x ∈ layer5 (v^5*k^5), capWave q x

theorem fill_down (q : C22ProjectiveRoot) (d : Opposed u v) (hk : 0 ∉ K)
    (w : Signal) (he : ∀ k ∈ K, w 0 + w u*capWave q (k*u) + w v*capWave q (k*v) =
      -period q v k) : Circuit q K (holes u v) (removeFifth v) := by
  let W : Signal := fun t => w t + spike v 1 t
  refine ⟨W,1,one_ne_zero,?_⟩
  intro k h
  have hn : k ≠ 0 := fun h₀ => hk (h₀ ▸ h)
  have hv : v ∈ holes u v := by simp [holes]
  have hgap := Finset.add_sum_erase (layer5 (v^5))
    (fun t => capWave q (t*k)) (mem_layer5.mpr rfl)
  rw [scale_sum q (fifth_sign _ d.neg) hn] at hgap
  change capWave q (v*k) + (∑ t ∈ removeFifth v, capWave q (t*k)) = period q v k at hgap
  have hx : (∑ t ∈ holes u v, spike v 1 t * capWave q (t*k)) = capWave q (v*k) := by
    rw [Finset.sum_eq_single_of_mem v hv]
    · simp [spike,SevenOne.solo]
    · exact fun t _ ht => by simp [spike,SevenOne.solo,ht]
  simp only [W,add_mul,Finset.sum_add_distrib,hx,hole_value d q w k,one_mul]
  linear_combination he k h + hgap

theorem fill_level (q : C22ProjectiveRoot) (d : Opposed u v) (hs : s ≠ 0) :
    Circuit q (removeFifth s) (holes u v) (removeFifth v) := by
  refine fill_down q d (gap_live hs) (spike 0 (-period q v s)) ?_
  intro k hk
  simp only [spike,SevenOne.solo,ite_true,ite_eq_right d.pos,ite_eq_right d.neg,zero_mul,add_zero,
    period,(gap_mem.mp hk).1]

theorem reflected_transfer (q : C22ProjectiveRoot) (hu : u ≠ 0) {a b r t : F}
    (hd : a ≠ b) (he : r+t=a+b) (w : Signal)
    (hf : w 0+w u*capWave q (a*u)+w (-u)*capWave q (a*(-u)) =
      w 0+w u*capWave q (b*u)+w (-u)*capWave q (b*(-u))) :
    w 0+w u*capWave q (r*u)+w (-u)*capWave q (r*(-u)) =
      w 0+w u*capWave q (t*u)+w (-u)*capWave q (t*(-u)) := by
  have hl : w (-u) = w u*capWave q ((a+b)*u) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (separated_wave q (neg_ne_zero.mpr hu) hd))
    linear_combination hf - w u*wave_difference q (r := a) (s := b)
      (a := a) (b := b) rfl u
  rw [hl]
  linear_combination w u*wave_difference q he u

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
