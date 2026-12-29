module

public import Cyc22IntegralCross

/-! The cross-product has degree at most seven in orders one and two. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

variable {Q : Quad} {f g : Digits}

private theorem order1 (hf : Frames Q f g) (hi : Function.Injective Q.site) :
    f 1 5 * g 0 1 = g 1 2 ∧
    f 1 4 * g 0 1 + f 1 5 * g 0 0 = g 1 1 + f 0 3 * g 1 2 ∧
    f 1 3 * g 0 1 + f 1 4 * g 0 0 = g 1 0 + f 0 3 * g 1 1 + f 0 2 * g 1 2 ∧
    f 1 0 * g 0 0 = f 0 0 * g 1 0 := by
  let a0 := f 1 0 * g 0 0 - (f 0 0 * g 1 0)
  let a1 := f 1 1 * g 0 0 + f 1 0 * g 0 1 - (f 0 1 * g 1 0 + f 0 0 * g 1 1)
  let a2 := f 1 2 * g 0 0 + f 1 1 * g 0 1 - (f 0 2 * g 1 0 + f 0 1 * g 1 1 + f 0 0 * g 1 2)
  let a3 := f 1 3 * g 0 0 + f 1 2 * g 0 1 - (f 0 3 * g 1 0 + f 0 2 * g 1 1 + f 0 1 * g 1 2)
  let a4 := f 1 4 * g 0 0 + f 1 3 * g 0 1 - (g 1 0 + f 0 3 * g 1 1 + f 0 2 * g 1 2)
  let a5 := f 1 5 * g 0 0 + f 1 4 * g 0 1 - (g 1 1 + f 0 3 * g 1 2)
  let a6 := f 1 5 * g 0 1 - (g 1 2)
  let a7 := (0 : F)
  have he : ∀ z ∈ singletons Q,
      a0 +
      a1 * z +
      a2 * z ^ 2 +
      a3 * z ^ 3 +
      a4 * z ^ 4 +
      a5 * z ^ 5 +
      a6 * z ^ 6 +
      a7 * z ^ 7 = 0 := by
    intro z hz
    have e := hf.cross (by decide : 1 ≤ 4) z hz
    rw [quart, view_step _ 5,
      view_step _ 4,
      view_step _ 3,
      view_step _ 2,
      view_step _ 1,
      view_one,
      view_step _ 2,
      view_step _ 1,
      view_one] at e
    dsimp only [a0, a1, a2, a3, a4, a5, a6, a7]
    linear_combination e
  obtain ⟨h0, _, _, _, h4, h5, h6, _⟩ := test8 (singles hi).ge he
  dsimp only [a0, a1, a2, a3, a4, a5, a6, a7] at h0 h4 h5 h6
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h6
  · linear_combination h5
  · linear_combination h4
  · linear_combination h0

private theorem order2 (hf : Frames Q f g) (hi : Function.Injective Q.site) :
    f 2 6 * g 0 1 = g 2 3 ∧
    f 2 5 * g 0 1 + f 2 6 * g 0 0 = g 2 2 + f 0 3 * g 2 3 ∧
    f 2 4 * g 0 1 + f 2 5 * g 0 0 = g 2 1 + f 0 3 * g 2 2 + f 0 2 * g 2 3 := by
  let a0 := f 2 0 * g 0 0 - (f 0 0 * g 2 0)
  let a1 := f 2 1 * g 0 0 + f 2 0 * g 0 1 - (f 0 1 * g 2 0 + f 0 0 * g 2 1)
  let a2 := f 2 2 * g 0 0 + f 2 1 * g 0 1 - (f 0 2 * g 2 0 + f 0 1 * g 2 1 + f 0 0 * g 2 2)
  let a3 := f 2 3 * g 0 0 + f 2 2 * g 0 1 -
    (f 0 3 * g 2 0 + f 0 2 * g 2 1 + f 0 1 * g 2 2 + f 0 0 * g 2 3)
  let a4 := f 2 4 * g 0 0 + f 2 3 * g 0 1 -
    (g 2 0 + f 0 3 * g 2 1 + f 0 2 * g 2 2 + f 0 1 * g 2 3)
  let a5 := f 2 5 * g 0 0 + f 2 4 * g 0 1 - (g 2 1 + f 0 3 * g 2 2 + f 0 2 * g 2 3)
  let a6 := f 2 6 * g 0 0 + f 2 5 * g 0 1 - (g 2 2 + f 0 3 * g 2 3)
  let a7 := f 2 6 * g 0 1 - (g 2 3)
  have he : ∀ z ∈ singletons Q,
      a0 +
      a1 * z +
      a2 * z ^ 2 +
      a3 * z ^ 3 +
      a4 * z ^ 4 +
      a5 * z ^ 5 +
      a6 * z ^ 6 +
      a7 * z ^ 7 = 0 := by
    intro z hz
    have e := hf.cross (by decide : 2 ≤ 4) z hz
    rw [quart, view_step _ 6,
      view_step _ 5,
      view_step _ 4,
      view_step _ 3,
      view_step _ 2,
      view_step _ 1,
      view_one,
      view_step _ 3,
      view_step _ 2,
      view_step _ 1,
      view_one] at e
    dsimp only [a0, a1, a2, a3, a4, a5, a6, a7]
    linear_combination e
  obtain ⟨_, _, _, _, _, h5, h6, h7⟩ := test8 (singles hi).ge he
  dsimp only [a0, a1, a2, a3, a4, a5, a6, a7] at h5 h6 h7
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h7
  · linear_combination h6
  · linear_combination h5

theorem early (hf : Frames Q f g) (hi : Function.Injective Q.site) : Early f g := by
  obtain ⟨a, b, c, d⟩ := order1 hf hi
  obtain ⟨e, f', g'⟩ := order2 hf hi
  exact ⟨a, b, c, d, e, f', g'⟩

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
