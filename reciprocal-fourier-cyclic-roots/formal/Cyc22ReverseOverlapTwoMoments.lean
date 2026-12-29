module

public import Cyc22ReverseOverlapTerms
public import Cyc22ReverseOverlapReadbacks
public import Mathlib.Data.Finset.Card

/-! Three distinct actual short frequencies force the first two moments to vanish. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

open Polynomial

variable {H Y D : Keys} {B : F → F[X]} {p c d : F}

theorem distinct_squares (hd : D.card = 3) :
    ∃ t ∈ D, ∃ u ∈ D, t ^ 2 ≠ u ^ 2 := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
  by_contra bad
  have sub : D ⊆ ({u, -u} : Keys) := by
    intro t ht
    have same : t ^ 2 = u ^ 2 := by
      by_contra ne
      exact bad ⟨t, ht, u, hu, ne⟩
    have diff : (t-u) * (t+u) = 0 :=
      (show (t-u) * (t+u) = t^2-u^2 by ring).trans (sub_eq_zero.mpr same)
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases mul_eq_zero.mp diff with e | e
    · exact Or.inl (sub_eq_zero.mp e)
    · right
      calc
        _ = t + u - u := by ring
        _ = -u := by rw [e, zero_sub]
  have k := (Finset.card_le_card sub).trans (Finset.card_insert_le u ({-u} : Keys))
  rw [Finset.card_singleton, hd] at k
  omega

theorem Extracted.two_moments (a : Extracted H B p c d)
    (f : Flat Y D B) (hd : D.card = 3) :
    moment H Y 1 = 0 ∧ moment H Y 2 = 0 := by
  obtain ⟨t, ht, u, hu, ne⟩ := distinct_squares hd
  have diff : t ≠ u := fun eq => ne (congrArg (fun x : F => x^2) eq)
  have h₁ := f.one ht hu
  have h₂ := f.two ht hu
  rw [a.base_layer] at h₁
  rw [a.zero_layer, mul_zero, zero_add, a.base_layer] at h₂
  have scale : (t^2-u^2)/2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr ne) (by decide)
  have e₁ := (mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr diff)
  have e₂ := (mul_eq_zero.mp h₂).resolve_left scale
  exact ⟨(mul_eq_zero.mp e₁).resolve_left a.nz, (mul_eq_zero.mp e₂).resolve_left a.nz⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
