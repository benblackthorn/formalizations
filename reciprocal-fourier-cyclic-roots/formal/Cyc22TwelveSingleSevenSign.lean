module

public import Cyc22TwelveSingleSevenAlternatives

/-! A bit controls all nonzero labels except possibly one shifted centre. The value at zero is
  irrelevant. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Signed translated character condition away from zero and the translation singularity. -/
@[expose] def GoodSign (s : K → ℂ) (k : K) (a : ℂ) : Prop :=
  (a = 1 ∨ a = -1) ∧ ∀ v : K, v ≠ 0 → v ≠ -k → s v = a * chi (v+k)

theorem fifth_positive {x : K} (h : chi x = 1) : x^5 = 1 := by
  by_contra hn
  rw [chi, up, ite_eq_right hn] at h
  split at h <;> norm_num at h

theorem fifth_negative {x : K} (h : chi x = -1) : x^5 = -1 := by
  by_contra hn
  rw [chi, up, ite_eq_right hn] at h
  split at h <;> norm_num at h

theorem fifth_of_chi {x y : K} (hx : x ≠ 0) (h : chi x = chi y) :
    x^5 = y^5 := by
  rcases chi_sign hx with h₀|h₁
  · exact (fifth_positive h₀).trans (fifth_positive (h.symm.trans h₀)).symm
  · exact (fifth_negative h₁).trans (fifth_negative (h.symm.trans h₁)).symm

theorem common_domain (k l : K) :
    8 ≤ ((Finset.univ : Finset K) \ {0,-k,-l}).card := by
  have h₀ := Finset.card_insert_le (0 : K) {-k,-l}
  have h₁ := Finset.card_insert_le (-k) {-l}
  rw [Finset.card_singleton] at h₁
  have h₂ := Finset.le_card_sdiff ({0,-k,-l} : Finset K) Finset.univ
  rw [Finset.card_univ, show Fintype.card K = 11 from ZMod.card 11] at h₂
  omega

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
