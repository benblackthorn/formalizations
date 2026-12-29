module

public import Cyc22RestVanishing

/-! A constant and a linear quotient by the same even octic. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

variable {a b : F} {f g : Digits}

theorem Sheets.atOrder3 (h : Sheets a b f g) (hg : Good a b)
    {A : F} (ha : a^2 = A) (hb : b^2 = A) :
    f 3 6-g 3 3-4*g 3 5-(8-A)*(f 3 8-g 3 5) = 0 := by
  have he := test8 (le_of_eq hg.eight.symm)
    (a0 := f 3 0-(25*A)*(f 3 8-g 3 5))
    (a1 := f 3 1-4*g 3 0)
    (a2 := f 3 2-4*g 3 1-(-25-16*A)*(f 3 8-g 3 5))
    (a3 := f 3 3-g 3 0-4*g 3 2)
    (a4 := f 3 4-g 3 1-4*g 3 3-(16-8*A)*(f 3 8-g 3 5))
    (a5 := f 3 5-g 3 2-4*g 3 4)
    (a6 := f 3 6-g 3 3-4*g 3 5-(8-A)*(f 3 8-g 3 5))
    (a7 := f 3 7-g 3 4)
  have hz : f 3 6-g 3 3-4*g 3 5-(8-A)*(f 3 8-g 3 5) = 0 := by
    suffices h₀ : ∀ t ∈ stars a b,
        (f 3 0-(25*A)*(f 3 8-g 3 5)) +
        (f 3 1-4*g 3 0)*t +
        (f 3 2-4*g 3 1-(-25-16*A)*(f 3 8-g 3 5))*t^2 +
        (f 3 3-g 3 0-4*g 3 2)*t^3 +
        (f 3 4-g 3 1-4*g 3 3-(16-8*A)*(f 3 8-g 3 5))*t^4 +
        (f 3 5-g 3 2-4*g 3 4)*t^5 +
        (f 3 6-g 3 3-4*g 3 5-(8-A)*(f 3 8-g 3 5))*t^6 +
        (f 3 7-g 3 4)*t^7 = 0 by
      obtain ⟨_,_,_,_,_,_,h6,_⟩ := he h₀
      exact h6
    intro t ht
    have hh := h.cross (j := 3) (by decide) t ht
    change view (f 3) 9 t - hill t * view (g 3) 6 t = 0 at hh
    rw [unfold9,unfold6] at hh
    unfold hill at hh
    calc
      _ = view (f 3) 9 t - hill t * view (g 3) 6 t -
        vanish A t*(f 3 8-g 3 5) := by
          rw [unfold9,unfold6]
          unfold hill vanish
          ring
      _ = 0 := by
        rw [unfold9,unfold6]
        unfold hill
        rw [hh,zero_vanish ha hb ht,zero_mul,sub_zero]
  exact hz

theorem Sheets.atOrder4 (h : Sheets a b f g) (hg : Good a b)
    {A : F} (ha : a^2 = A) (hb : b^2 = A) :
    f 4 7-g 4 4-4*g 4 6-(8-A)*(f 4 9-g 4 6) = 0 := by
  have he := test8 (le_of_eq hg.eight.symm)
    (a0 := f 4 0-(25*A)*(f 4 8-g 4 5))
    (a1 := f 4 1-4*g 4 0-(25*A)*(f 4 9-g 4 6))
    (a2 := f 4 2-4*g 4 1-(-25-16*A)*(f 4 8-g 4 5))
    (a3 := f 4 3-g 4 0-4*g 4 2-(-25-16*A)*(f 4 9-g 4 6))
    (a4 := f 4 4-g 4 1-4*g 4 3-(16-8*A)*(f 4 8-g 4 5))
    (a5 := f 4 5-g 4 2-4*g 4 4-(16-8*A)*(f 4 9-g 4 6))
    (a6 := f 4 6-g 4 3-4*g 4 5-(8-A)*(f 4 8-g 4 5))
    (a7 := f 4 7-g 4 4-4*g 4 6-(8-A)*(f 4 9-g 4 6))
  have hz : f 4 7-g 4 4-4*g 4 6-(8-A)*(f 4 9-g 4 6) = 0 := by
    suffices h₀ : ∀ t ∈ stars a b,
        (f 4 0-(25*A)*(f 4 8-g 4 5)) +
        (f 4 1-4*g 4 0-(25*A)*(f 4 9-g 4 6))*t +
        (f 4 2-4*g 4 1-(-25-16*A)*(f 4 8-g 4 5))*t^2 +
        (f 4 3-g 4 0-4*g 4 2-(-25-16*A)*(f 4 9-g 4 6))*t^3 +
        (f 4 4-g 4 1-4*g 4 3-(16-8*A)*(f 4 8-g 4 5))*t^4 +
        (f 4 5-g 4 2-4*g 4 4-(16-8*A)*(f 4 9-g 4 6))*t^5 +
        (f 4 6-g 4 3-4*g 4 5-(8-A)*(f 4 8-g 4 5))*t^6 +
        (f 4 7-g 4 4-4*g 4 6-(8-A)*(f 4 9-g 4 6))*t^7 = 0 by
      obtain ⟨_,_,_,_,_,_,_,h7⟩ := he h₀
      exact h7
    intro t ht
    have hh := h.cross (j := 4) (by decide) t ht
    change view (f 4) 10 t - hill t * view (g 4) 7 t = 0 at hh
    rw [unfold10,unfold7] at hh
    unfold hill at hh
    calc
      _ = view (f 4) 10 t - hill t * view (g 4) 7 t -
        vanish A t*(f 4 8-g 4 5 + t*(f 4 9-g 4 6)) := by
          rw [unfold10,unfold7]
          unfold hill vanish
          ring
      _ = 0 := by
        rw [unfold10,unfold7]
        unfold hill
        rw [hh,zero_vanish ha hb ht,zero_mul,sub_zero]
  exact hz

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
