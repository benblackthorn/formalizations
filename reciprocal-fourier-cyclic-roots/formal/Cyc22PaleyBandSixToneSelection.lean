module

public import Cyc22PaleyBandSixTones

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Residues

/-- Field scale two or four selected by a Boolean. -/
@[expose] def factor : Bool → F
  | false => 2
  | true => 4

theorem at_highs (f : F → ℂ) {b : Bool} {r : F} (h : r ∈ highs b) :
    response f (sign b) (factor b*r) = sign b * delta f := by
  obtain ⟨h₂,g₂,h₄,g₄,h₅,g₅⟩ := six_tones f (sign b)
  cases b
  · simp only [highs,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · rw [show factor false * 2 = 4 by decide,h₄,sign,one_mul]
    · rw [show factor false * (-2) = -4 by decide,g₄,sign,one_mul]
    · rw [show factor false * 3 = -5 by decide,g₅]
    · rw [show factor false * (-3) = 5 by decide,h₅]
  · simp only [highs,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · rw [show factor true * 4 = 5 by decide,h₅]
    · rw [show factor true * (-4) = -5 by decide,g₅]
    · rw [show factor true * 5 = -2 by decide,g₂,sign,neg_one_mul]
    · rw [show factor true * (-5) = 2 by decide,h₂,sign,neg_one_mul]

theorem at_lows (f : F → ℂ) (b : Bool) {r : F} (h : r ∈ normD) :
    response f (sign b) (factor b*r) = -(sign b * delta f) := by
  obtain ⟨h₂,g₂,h₄,g₄,_⟩ := six_tones f (sign b)
  simp only [normD,Finset.mem_insert,Finset.mem_singleton] at h
  cases b <;> rcases h with rfl|rfl
  · rw [show factor false * 1 = 2 by decide,h₂,sign,one_mul]
  · rw [show factor false * (-1) = -2 by decide,g₂,sign,one_mul]
  · rw [show factor true * 1 = 4 by decide,h₄,sign,neg_one_mul,neg_neg]
  · rw [show factor true * (-1) = -4 by decide,g₄,sign,neg_one_mul,neg_neg]

theorem rescale (d r : F) (b : Bool) : factor b*r * (scale b*d) = r*d := by
  have h : factor b * scale b = 1 := by cases b <;> decide
  calc
    _ = factor b * scale b * (r*d) := by ring
    _ = r*d := by rw [h,one_mul]

end Residues

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
