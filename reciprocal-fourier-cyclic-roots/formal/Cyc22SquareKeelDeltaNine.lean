module

public import Cyc22SquareKeelPhysicalNine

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

/-- Unnormalized inverse character transform on the eleven keys. -/
@[expose] noncomputable def retro (q : ℂ) (F : Key → ℂ) (z : Key) :=
  ∑ t : Key,F t*W q (-z*t)

open Cyc22.GapThree renaming cyclic_sum → wave_sum

theorem retro_inner {q : ℂ} (hq : IsPrimitiveRoot q 22) (z x : Key) (u : ℂ) :
    (∑ t : Key, u*W q (x*t)*W q (-z*t)) =
      if x=z then 11*u else 0 := by
  simp only [mul_assoc,← Shared93.W_add hq,← add_mul,← Finset.mul_sum]
  rw [wave_sum hq,← sub_eq_add_neg]
  by_cases e : x=z
  · subst x
    simp [mul_comm]
  · simp [e,sub_ne_zero.mpr e]

theorem retro_at {q : ℂ} (hq : IsPrimitiveRoot q 22) (X : Finset Key)
    (u : Key → ℂ) (z : Key) :
    retro q (Harbor.tune (W q) X u) z = if z∈X then 11*u z else 0 := by
  unfold retro Harbor.tune
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [retro_inner hq]
  simp

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
