module

import Cyc22DigitsLabelCentralFlatSynthesis
public import Cyc22PaleyEightNoSpareCofactor

public section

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

variable {q : C22ProjectiveRoot} {y z : CentralFold.TripleJets.Labels} {x : F} {Q S : Signal}

theorem Depend.all (h : Depend q y Q x (z 0) (z 1) (z 2))
    (w : Within (insert x (Sites z)) Q) (t : F) :
    Cost q (Q x) (minor q y (z 0) (z 1) (z 2) * Q t) := by
  by_cases hm : t ∈ insert x (Sites z)
  · simp only [Sites,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨orbit y (z 0) (z 1) (z 2),orbit_mass _ _ _ _,by rw [minor,mul_comm]⟩
    · exact h.pay
    · rw [← minor_cycle q y (z 0) (z 1) (z 2)]
      exact h.cycle.pay
    rw [← minor_cycle q y (z 0) (z 1) (z 2),← minor_cycle q y (z 1) (z 2) (z 0)]
    exact h.cycle.cycle.pay
  have ht : Q t = 0 := Classical.byContradiction fun e => hm (w t e)
  exact ⟨0,map_zero _,by rw [ht,mul_zero,map_zero,mul_zero]⟩

theorem three_missing (q : C22ProjectiveRoot) (hz : Clean z) (hx : x ∉ Sites z)
    (hy : ∀ i, S (y i) = 0) (w : Within (insert x (Sites z)) (ft q S)) :
    Depend q (-y) (ft q S) x (z 0) (z 1) (z 2) := by
  intro i
  have he := synth_ft q S (y i)
  rw [synth,hy i,mul_zero] at he
  let f : F → ℂ := fun v => ft q S v * capWave q (-(v*y i))
  have hv : (∑ v, f v) = ∑ v ∈ insert x (Sites z), f v := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ h => ?_
    have ht : ft q S v = 0 := Classical.byContradiction fun e => h (w v e)
    dsimp only [f]
    rw [ht,zero_mul]
  change (∑ v, f v) = 0 at he
  rw [hv,Finset.sum_insert hx,three_sum hz] at he
  simpa only [col,CentralFold.TripleJets.wave,Pi.neg_apply,mul_neg,f] using he

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
