module

public import RFT31CyclicUnit
public import RFT31CyclicLags
import RFT31P17Unit

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre

open P17

variable {ξ ω t : ℂ} {x y : Time → ℂ}

theorem opposite_parameter (b : Bool) (t : ℂ) :
    parameter (!b) t = (parameter b t)⁻¹ := by
  cases b <;> simp [parameter]

theorem torsion_letter (b : Bool) (hξ : IsPrimitiveRoot ξ 3) (ht : IsOfFinOrder t)
    (j : Time) : IsOfFinOrder (letter b ξ t j) := by
  rw [letter_eq, sample]
  apply (IsOfFinOrder.pow (n := digit j) (hξ.isOfFinOrder (by decide))).mul
  unfold bit
  split
  · exact (parameter_root (IsPrimitiveRoot.orderOf t) b).isOfFinOrder ht.orderOf_pos.ne'
  · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by decide, one_pow _⟩

theorem literal_mate (b : Bool) (hξ : IsPrimitiveRoot ξ 3) (ht : ‖t‖ = 1) :
    letter (!b) ξ t ∈ mates (letter b ξ t) := by
  refine ⟨first_letter _ _ _, signed_unitRow b hξ ht, signed_unitRow (!b) hξ ht, ?_⟩
  intro h hh
  have hp : parameter b t * (parameter b t)⁻¹ = 1 := by
    rw [← unit_inverse (signed_unit b ht)]
    exact unit_product (signed_unit b ht)
  rw [period_letter b hξ ht, period_letter (!b) hξ ht, opposite_parameter, inv_inv,
    all_lags hξ hp, ite_eq_right hh]

theorem fixed_of_opposite (b : Bool) (hξ : IsPrimitiveRoot ξ 3)
    (hω : IsPrimitiveRoot ω 26) (ht : ‖t‖ = 1)
    (hs : passes (power (!b) ξ ω t)) : fixedAt b ξ ω t := by
  have hm := literal_mate b hξ ht
  have hf := finite_of_passes hω hs
  have he := mate_iff hω hm (signed_profile (!b) hξ ht ω)
  exact ⟨first_letter b ξ t, hm, hf, he, finite_mates hf he⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre
