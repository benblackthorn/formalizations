module

public import Cyc22SquareKeelDeltaNine

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

/-- Inverse character transform normalized by eleven. -/
noncomputable def restored (q : ℂ) (F : Key → ℂ) (x : Key) :=
  retro q F x/11

theorem restore_all {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (F : Key → ℂ) (t : Key) :
    Harbor.tune (W q) Finset.univ (restored q F) t = F t := by
  have h : ∀ s : Key, (∑ x : Key,F s*W q (-x*s)*W q (x*t)) =
      if s=t then 11*F s else 0 := by
    intro s
    have a := retro_inner hq s t (F s)
    simp only [show (t=s) ↔ (s=t) from eq_comm] at a
    refine Eq.trans ?_ a
    apply Finset.sum_congr rfl
    intro i _
    rw [show -i*s= -s*i by ring,show i*t=t*i by ring]
    ring
  have e : (∑ x : Key,retro q F x*W q (x*t)) = 11*F t := by
    simp only [retro,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [h]
    simp
  unfold Harbor.tune restored
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,←Finset.sum_mul]
  rw [e]
  ring

theorem restore_on {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {F : Key → ℂ} {X : Finset Key} (h : ∀ z∈Xᶜ,retro q F z=0) :
    Harbor.tune (W q) X (restored q F) = F := by
  funext t
  refine Eq.trans ?_ (restore_all hq F t)
  unfold Harbor.tune
  apply Finset.sum_subset (Finset.subset_univ X)
  intro z _ hz
  rw [restored,h z (Finset.mem_compl.mpr hz),zero_div,zero_mul]

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
