module

import Cyc22EraseSplitPower
public import Cyc22PaleyBandEightFifthComparison

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
  renaming fermat → power_eleven

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

open Polynomial

theorem shift_eleven (y : F) : (X-C y)^11-(X-C y) = fieldPoly := by
  have h₁₁ : (11:F[X]) = 0 := by
    rw [← map_ofNat (C : F →+* F[X]),show (11 : F) = 0 by decide,map_zero]
  have hy : (C y)^11 = C y := by rw [← map_pow,power_eleven]
  rw [fieldPoly]
  linear_combination
    (-X^10*C y + 5*X^9*(C y)^2 - 15*X^8*(C y)^3 + 30*X^7*(C y)^4 -
      42*X^6*(C y)^5 + 42*X^5*(C y)^6 - 30*X^4*(C y)^7 +
      15*X^3*(C y)^8 - 5*X^2*(C y)^9 + X*(C y)^10)*h₁₁ - hy

theorem fifth_polynomial {G : F[X]} {y : F}
    (h : (G^2-1)*(X-C y) = fieldPoly) :
    G = (X-C y)^5 ∨ G = -((X-C y)^5) := by
  rw [← shift_eleven y] at h
  have he : G^2 = ((X-C y)^5)^2 := by
    apply mul_right_cancel₀ (X_sub_C_ne_zero y)
    linear_combination h
  have hz : (G-(X-C y)^5)*(G+(X-C y)^5) = 0 := by linear_combination he
  rcases mul_eq_zero.mp hz with e|e
  · exact Or.inl (sub_eq_zero.mp e)
  · exact Or.inr (eq_neg_of_add_eq_zero_left e)

/-- Opposite translated fifth-power signs on the short and complementary column sets. -/
@[expose] def SignPair (H N : Keys) (y e : F) : Prop :=
  y ∈ H ∧ (e = 1 ∨ e = -1) ∧
  (∀ t ∈ (H ∪ N)ᶜ, (t-y)^5 = e) ∧ (∀ t ∈ N, (t-y)^5 = -e)

theorem center_sign {h n : Three} (hs : h.total = 0) (hd : Disjoint h.sites n.sites)
    (h₀ : flux h n 0 = 0) (h₁ : flux h n 1 = 0) :
    ∃ y e : F, SignPair h.sites n.sites y e := by
  obtain ⟨G,s⟩ := interpolate_signs hs hd h₀ h₁
  obtain ⟨y,hy,hf⟩ := s.factor hs
  rcases fifth_polynomial hf with rfl|rfl
  · refine ⟨y,1,hy,Or.inl rfl,?_,?_⟩
    · exact fun t ht => by simpa using s.plus t ht
    · exact fun t ht => by simpa using s.minus t ht
  · refine ⟨y,-1,hy,Or.inr rfl,?_,?_⟩
    · intro t ht
      simpa using congrArg Neg.neg (s.plus t ht)
    · intro t ht
      simpa using congrArg Neg.neg (s.minus t ht)

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
