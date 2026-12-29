module

public import Cyc22PaleyBandEightTieOriginalCut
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

variable {u v a b : F}

theorem opposite_self (hu : u ≠ 0) : Opposed u (-u) :=
  ⟨hu,by ring⟩

theorem hole_value (d : Opposed u v) (q : C22ProjectiveRoot) (w : Signal) (k : F) :
    (∑ t ∈ holes u v, w t * capWave q (t*k)) =
      w 0 + w u * capWave q (k*u) + w v * capWave q (k*v) := by
  rw [holes,Finset.sum_insert (by simp [d.pos.symm,d.neg.symm] : 0 ∉ ({u,v} : Keys)),
    Finset.sum_insert (by simp [d.ne] : u ∉ ({v} : Keys)),Finset.sum_singleton,
    zero_mul,capWave_zero,mul_one,mul_comm u k,mul_comm v k,add_assoc]

theorem separated_wave (q : C22ProjectiveRoot) (hu : u ≠ 0) (hd : a ≠ b) :
    capWave q (a*u) ≠ capWave q (b*u) := by
  have hc : ({0,u} : Keys).card = ({a,b} : Keys).card := by
    rw [Finset.card_insert_of_notMem (by simp [hu.symm] : 0 ∉ ({u} : Keys)),
      Finset.card_insert_of_notMem (by simp [hd] : a ∉ ({b} : Keys)),
      Finset.card_singleton,Finset.card_singleton]
  obtain ⟨w,hw,he⟩ := interpolate q hc (fun t => if t = a then 1 else 0)
  have ha := he a (by simp)
  have hb := he b (by simp)
  intro heq
  rw [within_ft q hw,Finset.sum_insert (by simp [hu.symm] : 0 ∉ ({u} : Keys)),
    Finset.sum_singleton,mul_zero,heq,ite_eq_left rfl] at ha
  rw [within_ft q hw,Finset.sum_insert (by simp [hu.symm] : 0 ∉ ({u} : Keys)),
    Finset.sum_singleton,mul_zero,ite_eq_right hd.symm] at hb
  exact one_ne_zero (ha.symm.trans hb)

theorem wave_difference (q : C22ProjectiveRoot) {r s : F} (he : r+s=a+b) (u : F) :
    capWave q ((a+b)*u) * (capWave q (r*(-u)) - capWave q (s*(-u))) =
      capWave q (s*u) - capWave q (r*u) := by
  rw [← he,mul_sub,← capWave_add,← capWave_add,
    show (r+s)*u+r*(-u)=s*u by ring,show (r+s)*u+s*(-u)=r*u by ring]

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
