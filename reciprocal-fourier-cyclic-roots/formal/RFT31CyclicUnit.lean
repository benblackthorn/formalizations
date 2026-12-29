module

public import RFT31CyclicMates
public import RFT31P17Literal
import RFT31P17Unit

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre

open BoundaryFibre

variable {ξ ω t : ℂ} {x y : Time → ℂ}

theorem unit_profile (hx : unitRow x) (ω : ℂ) (k : Time) :
    profile (forward ω) (backward ω) x k =
    (∑ j, x j * forward ω k j) * (starRingEnd ℂ) (∑ j, x j * forward ω k j) := by
  have h (i : Time) : (starRingEnd ℂ) (x i) = (x i)⁻¹ := P17.unit_inverse (hx i)
  unfold profile BoundaryFibre.read backward inverse
  rw [map_sum]
  simp only [map_mul, h, mul_comm]

theorem first_letter (b : Bool) (ξ t : ℂ) : P17.letter b ξ t 0 = 1 := by
  rw [P17.letter_eq]
  change ξ ^ 0 * (1 : ℂ) = 1
  rw [pow_zero, one_mul]

theorem signed_unitRow (b : Bool) (hξ : IsPrimitiveRoot ξ 3) (ht : ‖t‖ = 1) :
    unitRow (P17.letter b ξ t) := by
  intro j
  rw [P17.letter_eq, P17.sample, norm_mul, norm_pow, hξ.norm'_eq_one (by decide), one_pow,
    one_mul]
  unfold P17.bit
  split
  · exact P17.signed_unit b ht
  · exact norm_one

theorem period_letter (b : Bool) (hξ : IsPrimitiveRoot ξ 3) (ht : ‖t‖ = 1) (h : Time) :
    period (P17.letter b ξ t) h =
      P17.lag ξ (P17.parameter b t) (P17.parameter b t)⁻¹ h := by
  have hi (j : Time) : (P17.letter b ξ t j)⁻¹ =
      P17.sample (ξ ^ 2) (P17.parameter b t)⁻¹ j := by
    rw [← P17.unit_inverse (signed_unitRow b hξ ht j), P17.letter_eq]
    exact P17.sample_at_unit hξ (P17.signed_unit b ht) j
  unfold period P17.lag
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [div_eq_mul_inv, hi, P17.letter_eq]

theorem signed_profile (b : Bool) (hξ : IsPrimitiveRoot ξ 3) (ht : ‖t‖ = 1)
    (ω : ℂ) (k : Time) :
    profile (forward ω) (backward ω) (P17.letter b ξ t) k = P17.power b ξ ω t k :=
  unit_profile (signed_unitRow b hξ ht) ω k

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre
