module

public import Cyc22PaleyBandEightHighSecant

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide
  renaming chi → beam

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open BandSeven.Parity

private theorem reciprocal (a b c d u v : ℂ)
    (hu : u*v = 1) (hz : u ≠ 0) (hp : a*b*c*d = 1)
    (hr : (u-a)*(u-b)*(u-c)*(u-d) = 0) :
    (a*b+a*c+a*d+b*c+b*d+c*d) + (-(a+b+c+d))*u +
    (-(a*b*c+a*b*d+a*c*d+b*c*d))*v + 1*(u^2+v^2) = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hz)
  linear_combination hr - hp +
    (-(a*b*c+a*b*d+a*c*d+b*c*d)*u + u*v + 1)*hu

theorem second_circuit (q : C22ProjectiveRoot) {h : F} (hh : h ≠ 0)
    (p : Panel) (hs : p.total = 0) :
    Circuit q p.points (triple h) (dyad (2*h)) := by
  let w := beam q h
  have hd : 2*h ≠ 0 := mul_ne_zero (by decide) hh
  have hp : w p.a * w p.b * w p.c * w p.d = 1 := by
    dsimp only [w,beam]
    rw [← capWave_add,← capWave_add,← capWave_add,
      show h*p.a+h*p.b+h*p.c+h*p.d = h*p.total by unfold Panel.total; ring,
      hs,mul_zero,capWave_zero]
  let a := w p.a
  let b := w p.b
  let c := w p.c
  let d := w p.d
  refine complete hh hd (a*b+a*c+a*d+b*c+b*d+c*d)
    (-(a+b+c+d)) (-(a*b*c+a*b*d+a*c*d+b*c*d)) 1 one_ne_zero ?_
  intro t ht
  rw [beam_double]
  refine reciprocal a b c d _ _ (beam_inv q h t) (capWave_ne q (h*t)) hp ?_
  rw [Panel.mem] at ht
  rcases ht with he|he|he|he <;> simp [he,a,b,c,d,w]

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
