module

public import Cyc22PaleyInverse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Unit function supported at the chosen residue. -/
@[expose] def unitPulse (y : F) (u : F) : ℂ := if u = y then 1 else 0

theorem pulse_self (y : F) : unitPulse y y = 1 := ite_eq_left rfl

theorem pulse_ne (y : F) : unitPulse y ≠ 0 := by
  intro e
  exact one_ne_zero ((pulse_self y).symm.trans (congrFun e y))

theorem pulse_within (y : F) : Within {y} (unitPulse y) := by
  intro i hi
  exact Finset.mem_singleton.mpr (by by_contra hn; exact hi (ite_eq_right hn))

/-- The missing column, not an arbitrary sign in its place, supplies
the free Fourier value. C is the plus channel and D the minus channel. -/
@[expose] def holeWord (q : C22ProjectiveRoot) (C D : Keys) (h y : F) (g : ℂ)
    (r : F) : ℂ :=
  if r ∈ C then -ft q (unitPulse y) r
  else if r ∈ D then ft q (unitPulse y) r else capWave q (h*y) * g

variable {C D : Keys} {h : F}

theorem inverse_read (q : C22ProjectiveRoot) (a : OneHole C D h) (y x : F) (g : ℂ) :
    inverseWord q (holeWord q C D h y g) x * capWave q (h*x) * 11 =
      capWave q (h*y) *
        (g - spectrum (c22ActualCRTPrimeRoot q) (recentre h C) (recentre h D) (y-x)) := by
  let W := holeWord q C D h y g
  let H (r : F) := W r * capWave q ((h-r)*x)
  have hz : h ∉ C ∪ D := by rw [a.all_but]; exact Finset.notMem_erase _ _
  have ho : H h = capWave q (h*y) * g := by
    have hc : h ∉ C := fun e => hz (Finset.mem_union.mpr (.inl e))
    have hd : h ∉ D := fun e => hz (Finset.mem_union.mpr (.inr e))
    simp only [H,W,holeWord,ite_eq_right hc,ite_eq_right hd,sub_self,zero_mul,capWave_zero,mul_one]
  have hc : (∑ r ∈ C, H r) = -(∑ r ∈ C, probe q (unitPulse y) h x r) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [H,W,holeWord,ite_eq_left hr,neg_mul,probe]
  have hd : (∑ r ∈ D, H r) = ∑ r ∈ D, probe q (unitPulse y) h x r := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hn : r ∉ C := fun e => Finset.disjoint_left.mp a.separate e hr
    simp only [H,W,holeWord,ite_eq_right hn,ite_eq_left hr,probe]
  have he := probe_spectrum q (pulse_within y) h x C D
  rw [pulse_self,one_mul] at he
  rw [inverse_shift]
  change (∑ r : F, H r) = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h),← a.all_but,
    Finset.sum_union a.separate,ho,hc,hd,mul_sub,← he]
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
