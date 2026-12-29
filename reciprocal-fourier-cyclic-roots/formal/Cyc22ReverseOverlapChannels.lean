module

public import Cyc22ReverseOverlapAdjust

/-! A nonzero relation remains nonzero; the two signed column equations keep their assignments. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

theorem adjust_sum (q : C22ProjectiveRoot) (y m : F) (A B : Signal) :
    adjust q y m A + adjust q y m B = adjust q y m (A + B) := by
  funext x
  simp only [Pi.add_apply, adjust, add_mul]

theorem adjust_difference (q : C22ProjectiveRoot) (y m : F) (A B : Signal) :
    adjust q y m A - adjust q y m B = adjust q y m (A - B) := by
  funext x
  simp only [Pi.sub_apply, adjust, sub_mul]

theorem adjust_zeros {q : C22ProjectiveRoot} {A : Signal} {S : Keys}
    (y m : F) (w : Zeros S (ft q A)) : Zeros (moved m S) (ft q (adjust q y m A)) := by
  intro t ht
  have z := (adjust_wave q y m A t).trans (w (t + m) (translated.mp ht))
  exact (mul_eq_zero.mp z).resolve_right (phase_ne q _)

theorem adjust_channels {q : C22ProjectiveRoot} {A B : Signal} {R S C D : Keys}
    (g : ChannelsAt q R S C D A B) (y m : F) :
    ChannelsAt q (moved y R) (moved y S) (moved m C) (moved m D)
      (adjust q y m A) (adjust q y m B) := by
  refine ⟨adjust_within q y m g.left, adjust_within q y m g.right, ?_, ?_, ?_⟩
  · rw [adjust_sum]
    exact adjust_zeros y m g.plus
  · rw [adjust_difference]
    exact adjust_zeros y m g.minus
  · intro both
    exact g.nontrivial ⟨adjust_zero both.1, adjust_zero both.2⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
