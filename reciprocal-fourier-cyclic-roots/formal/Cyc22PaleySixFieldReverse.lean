module

public import Cyc22PaleySixFieldAttach
public import Cyc22PaleySixFieldEliminate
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

variable {q : C22ProjectiveRoot} {A B : Signal} {k l z d : F} {C : Keys}

/-- No overlap hypothesis on the original columns. The two evaluations
are made with the same row coefficients and the same affine origin. -/
theorem reverse_columns (g : ChannelsAt q (X k l) (Y k l) C (shorter z d) A B)
    (hl : l ≠ 0) (hd : d ≠ 0) (hc : C.card = 5) : C = longer z d := by
  obtain ⟨r,hr,he⟩ := coordinates z hd hc
  have hh := mul_ne_zero hl hd
  have hk : r.keys = Five.normC := by
    apply Lacuna.joint_template q _ _ hr hh
    intro s hs
    have hi : Function.Injective (fun x : F => l*d*(x-s)) := by
      intro x y e
      exact five_shift_cancel s (mul_left_cancel₀ hh e)
    have hv : z+s*d ∈ shorter z d := by
      rcases hs with rfl|rfl <;> simp [shorter,sub_eq_add_neg]
    refine ⟨?_,coefficients q A B k l (z+s*d),coefficients_live g _,
      coefficients_clear g hl _ r z d s he rfl,coefficients_sign g hl hv⟩
    rw [Five.shift,five_map,Finset.card_image_of_injective _ hi,hr]
  rw [he,hk,longer_read]

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
