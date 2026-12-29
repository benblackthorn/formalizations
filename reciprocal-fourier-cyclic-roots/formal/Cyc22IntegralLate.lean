module

public import Cyc22IntegralCross

/-! Remove the two excess powers at the actual eight roots, rather than discarding them. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

variable {Q : Quad} {f g : Digits} {c : F}

private theorem order3 (hf : Frames Q f g) (hi : Function.Injective Q.site)
    (m : Omitted Q 0) (l : Leading Q 0 0 c f g) :
    (f 3 5 - f 3 7) * g 0 1 = 5 * g 3 4 + g 3 2 := by
  let a0 := f 3 0 * g 0 0 - (f 0 0 * g 3 0)
  let a1 := f 3 1 * g 0 0 + f 3 0 * g 0 1 - (f 0 1 * g 3 0 + f 0 0 * g 3 1)
  let a2 := f 3 2 * g 0 0 + f 3 1 * g 0 1 - (f 0 2 * g 3 0 + f 0 1 * g 3 1 + f 0 0 * g 3 2)
  let a3 := f 3 3 * g 0 0 + f 3 2 * g 0 1 -
    (f 0 3 * g 3 0 + f 0 2 * g 3 1 + f 0 1 * g 3 2 + f 0 0 * g 3 3)
  let a4 := f 3 4 * g 0 0 + f 3 3 * g 0 1 -
    (g 3 0 + f 0 3 * g 3 1 + f 0 2 * g 3 2 + f 0 1 * g 3 3 + f 0 0 * g 3 4)
  let a5 := f 3 5 * g 0 0 + f 3 4 * g 0 1 -
    (g 3 1 + f 0 3 * g 3 2 + f 0 2 * g 3 3 + f 0 1 * g 3 4)
  let a6 := f 3 6 * g 0 0 + f 3 5 * g 0 1 - (g 3 2 + f 0 3 * g 3 3 + f 0 2 * g 3 4)
  let a7 := f 3 7 * g 0 0 + f 3 6 * g 0 1 - (g 3 3 + f 0 3 * g 3 4)
  let a8 := f 3 7 * g 0 1 - (g 3 4)
  have he : ∀ z ∈ singletons Q,
      (a0 - a8) +
      a1 * z +
      (a2 - a8) * z ^ 2 +
      a3 * z ^ 3 +
      (a4 - a8) * z ^ 4 +
      a5 * z ^ 5 +
      (a6 - a8) * z ^ 6 +
      a7 * z ^ 7 = 0 := by
    intro z hz
    have e := hf.cross (by decide : 3 ≤ 4) z hz
    rw [quart, view_step _ 7,
      view_step _ 6,
      view_step _ 5,
      view_step _ 4,
      view_step _ 3,
      view_step _ 2,
      view_step _ 1,
      view_one,
      view_step _ 4,
      view_step _ 3,
      view_step _ 2,
      view_step _ 1,
      view_one] at e
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz
    have x := m.even s
    dsimp only [a0, a1, a2, a3, a4, a5, a6, a7, a8]
    linear_combination e - (f 3 7 * g 0 1 - g 3 4) * x
  obtain ⟨_, _, _, _, _, _, h6, _⟩ := test8 (singles hi).ge he
  dsimp only [a6, a8] at h6
  have hp : f 0 2 = 6 := by rw [l.p]; decide
  have hl : g 0 0 = 0 := by rw [l.constant, mul_zero, neg_zero]
  rw [hp, l.h, hl] at h6
  linear_combination h6

private theorem order4 (hf : Frames Q f g) (hi : Function.Injective Q.site)
    (m : Omitted Q 0) (l : Leading Q 0 0 c f g) :
    (f 4 6 - f 4 8) * g 0 1 = 5 * g 4 5 + g 4 3 := by
  let a0 := f 4 0 * g 0 0 - (f 0 0 * g 4 0)
  let a1 := f 4 1 * g 0 0 + f 4 0 * g 0 1 - (f 0 1 * g 4 0 + f 0 0 * g 4 1)
  let a2 := f 4 2 * g 0 0 + f 4 1 * g 0 1 - (f 0 2 * g 4 0 + f 0 1 * g 4 1 + f 0 0 * g 4 2)
  let a3 := f 4 3 * g 0 0 + f 4 2 * g 0 1 -
    (f 0 3 * g 4 0 + f 0 2 * g 4 1 + f 0 1 * g 4 2 + f 0 0 * g 4 3)
  let a4 := f 4 4 * g 0 0 + f 4 3 * g 0 1 -
    (g 4 0 + f 0 3 * g 4 1 + f 0 2 * g 4 2 + f 0 1 * g 4 3 + f 0 0 * g 4 4)
  let a5 := f 4 5 * g 0 0 + f 4 4 * g 0 1 -
    (g 4 1 + f 0 3 * g 4 2 + f 0 2 * g 4 3 + f 0 1 * g 4 4 + f 0 0 * g 4 5)
  let a6 := f 4 6 * g 0 0 + f 4 5 * g 0 1 -
    (g 4 2 + f 0 3 * g 4 3 + f 0 2 * g 4 4 + f 0 1 * g 4 5)
  let a7 := f 4 7 * g 0 0 + f 4 6 * g 0 1 - (g 4 3 + f 0 3 * g 4 4 + f 0 2 * g 4 5)
  let a8 := f 4 8 * g 0 0 + f 4 7 * g 0 1 - (g 4 4 + f 0 3 * g 4 5)
  let a9 := f 4 8 * g 0 1 - (g 4 5)
  have he : ∀ z ∈ singletons Q,
      (a0 - a8) +
      (a1 - a9) * z +
      (a2 - a8) * z ^ 2 +
      (a3 - a9) * z ^ 3 +
      (a4 - a8) * z ^ 4 +
      (a5 - a9) * z ^ 5 +
      (a6 - a8) * z ^ 6 +
      (a7 - a9) * z ^ 7 = 0 := by
    intro z hz
    have e := hf.cross (by decide : 4 ≤ 4) z hz
    rw [quart, view_step _ 8,
      view_step _ 7,
      view_step _ 6,
      view_step _ 5,
      view_step _ 4,
      view_step _ 3,
      view_step _ 2,
      view_step _ 1,
      view_one,
      view_step _ 5,
      view_step _ 4,
      view_step _ 3,
      view_step _ 2,
      view_step _ 1,
      view_one] at e
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz
    have x := m.even s
    dsimp only [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    linear_combination e - ((f 4 8 * g 0 0 + f 4 7 * g 0 1 -
      (g 4 4 + f 0 3 * g 4 5)) + (f 4 8 * g 0 1 - g 4 5) * Q.site s) * x
  obtain ⟨_, _, _, _, _, _, _, h7⟩ := test8 (singles hi).ge he
  dsimp only [a7, a9] at h7
  have hp : f 0 2 = 6 := by rw [l.p]; decide
  have hl : g 0 0 = 0 := by rw [l.constant, mul_zero, neg_zero]
  rw [hp, l.h, hl] at h7
  linear_combination h7

theorem late (hf : Frames Q f g) (hi : Function.Injective Q.site)
    (m : Omitted Q 0) (l : Leading Q 0 0 c f g) : Late f g :=
  ⟨order3 hf hi m l, order4 hf hi m l⟩

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
