module

public import Cyc22RestReads

/-! Eight distinct sites force the first three polynomial identities. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

variable {a b : F} {f g : Digits}

theorem Sheets.atOrder0 (h : Sheets a b f g) (hg : Good a b) :
    f 0 5-g 0 2 = 0 ∧
    f 0 4-g 0 1 = 0 ∧
    f 0 3-g 0 0-4*g 0 2 = 0 := by
  have he := test8 (le_of_eq hg.eight.symm)
    (a0 := f 0 0)
    (a1 := f 0 1-4*g 0 0)
    (a2 := f 0 2-4*g 0 1)
    (a3 := f 0 3-g 0 0-4*g 0 2)
    (a4 := f 0 4-g 0 1)
    (a5 := f 0 5-g 0 2)
    (a6 := 0)
    (a7 := 0)
  have hz : f 0 5-g 0 2 = 0 ∧
    f 0 4-g 0 1 = 0 ∧
    f 0 3-g 0 0-4*g 0 2 = 0 := by
    suffices h₀ : ∀ t ∈ stars a b,
        (f 0 0) +
        (f 0 1-4*g 0 0)*t +
        (f 0 2-4*g 0 1)*t^2 +
        (f 0 3-g 0 0-4*g 0 2)*t^3 +
        (f 0 4-g 0 1)*t^4 +
        (f 0 5-g 0 2)*t^5 +
        (0)*t^6 +
        (0)*t^7 = 0 by
      obtain ⟨_,_,_,h3,h4,h5,_,_⟩ := he h₀
      exact ⟨h5,h4,h3⟩
    intro t ht
    have hh := h.cross (j := 0) (by decide) t ht
    change view (f 0) 6 t - hill t * view (g 0) 3 t = 0 at hh
    rw [unfold6,unfold3] at hh
    unfold hill at hh
    calc
      _ = view (f 0) 6 t - hill t * view (g 0) 3 t := by
          rw [unfold6,unfold3]
          unfold hill
          ring
      _ = 0 := by
        rw [unfold6,unfold3]
        unfold hill
        rw [hh]
  exact hz

theorem Sheets.atOrder1 (h : Sheets a b f g) (hg : Good a b) :
    f 1 6-g 1 3 = 0 ∧
    f 1 4-g 1 1-4*g 1 3 = 0 := by
  have he := test8 (le_of_eq hg.eight.symm)
    (a0 := f 1 0)
    (a1 := f 1 1-4*g 1 0)
    (a2 := f 1 2-4*g 1 1)
    (a3 := f 1 3-g 1 0-4*g 1 2)
    (a4 := f 1 4-g 1 1-4*g 1 3)
    (a5 := f 1 5-g 1 2)
    (a6 := f 1 6-g 1 3)
    (a7 := 0)
  have hz : f 1 6-g 1 3 = 0 ∧
    f 1 4-g 1 1-4*g 1 3 = 0 := by
    suffices h₀ : ∀ t ∈ stars a b,
        (f 1 0) +
        (f 1 1-4*g 1 0)*t +
        (f 1 2-4*g 1 1)*t^2 +
        (f 1 3-g 1 0-4*g 1 2)*t^3 +
        (f 1 4-g 1 1-4*g 1 3)*t^4 +
        (f 1 5-g 1 2)*t^5 +
        (f 1 6-g 1 3)*t^6 +
        (0)*t^7 = 0 by
      obtain ⟨_,_,_,_,h4,_,h6,_⟩ := he h₀
      exact ⟨h6,h4⟩
    intro t ht
    have hh := h.cross (j := 1) (by decide) t ht
    change view (f 1) 7 t - hill t * view (g 1) 4 t = 0 at hh
    rw [unfold7,unfold4] at hh
    unfold hill at hh
    calc
      _ = view (f 1) 7 t - hill t * view (g 1) 4 t := by
          rw [unfold7,unfold4]
          unfold hill
          ring
      _ = 0 := by
        rw [unfold7,unfold4]
        unfold hill
        rw [hh]
  exact hz

theorem Sheets.atOrder2 (h : Sheets a b f g) (hg : Good a b) :
    f 2 7-g 2 4 = 0 ∧
    f 2 6-g 2 3 = 0 ∧
    f 2 5-g 2 2-4*g 2 4 = 0 := by
  have he := test8 (le_of_eq hg.eight.symm)
    (a0 := f 2 0)
    (a1 := f 2 1-4*g 2 0)
    (a2 := f 2 2-4*g 2 1)
    (a3 := f 2 3-g 2 0-4*g 2 2)
    (a4 := f 2 4-g 2 1-4*g 2 3)
    (a5 := f 2 5-g 2 2-4*g 2 4)
    (a6 := f 2 6-g 2 3)
    (a7 := f 2 7-g 2 4)
  have hz : f 2 7-g 2 4 = 0 ∧
    f 2 6-g 2 3 = 0 ∧
    f 2 5-g 2 2-4*g 2 4 = 0 := by
    suffices h₀ : ∀ t ∈ stars a b,
        (f 2 0) +
        (f 2 1-4*g 2 0)*t +
        (f 2 2-4*g 2 1)*t^2 +
        (f 2 3-g 2 0-4*g 2 2)*t^3 +
        (f 2 4-g 2 1-4*g 2 3)*t^4 +
        (f 2 5-g 2 2-4*g 2 4)*t^5 +
        (f 2 6-g 2 3)*t^6 +
        (f 2 7-g 2 4)*t^7 = 0 by
      obtain ⟨_,_,_,_,_,h5,h6,h7⟩ := he h₀
      exact ⟨h7,h6,h5⟩
    intro t ht
    have hh := h.cross (j := 2) (by decide) t ht
    change view (f 2) 8 t - hill t * view (g 2) 5 t = 0 at hh
    rw [unfold8,unfold5] at hh
    unfold hill at hh
    calc
      _ = view (f 2) 8 t - hill t * view (g 2) 5 t := by
          rw [unfold8,unfold5]
          unfold hill
          ring
      _ = 0 := by
        rw [unfold8,unfold5]
        unfold hill
        rw [hh]
  exact hz

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
