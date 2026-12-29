module

public import Cyc22PaleySixFieldPair
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

theorem line_shape {q : C22ProjectiveRoot} {A B : Signal} {M : Keys} {w h d : F}
    (g : ChannelsAt q M {w} (outer h d) (inner h d) A B)
    (hm : M.card = 5) (hd : d ≠ 0) :
    ∃ a b : F, Separate a b ∧ recentre w M = {0,a,-a,b,-b} := by
  obtain ⟨r,ht⟩ := list_keys (C := M.image (tones d w))
    (by rw [Finset.card_image_of_injective _ (tone_inj hd w),hm])
  obtain ⟨hz,hn⟩ := r.radius (odd_line g hm hd r ht)
  have he (x : F) : x ∈ recentre w M ↔ 2*d*x ∈ r.keys := by
    rw [← ht,recentre,Finset.mem_image,Finset.mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,hi,rfl⟩
    · rintro ⟨i,hi,hu⟩
      exact ⟨i,hi,mul_left_cancel₀ (mul_ne_zero (show (2:F) ≠ 0 by decide) hd) hu⟩
  apply two_radii
  · rw [recentre,Finset.card_image_of_injective _ (five_shift_cancel w),hm]
  · rw [he,mul_zero]
    exact hz
  · intro x hx
    rw [he,mul_neg]
    exact hn _ ((he x).mp hx)

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
