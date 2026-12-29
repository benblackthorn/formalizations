module

public import RFT31P26LiteralLag
public import RFT31P26PowerLags
public import RFT31P26PassesTransport
public import RFT31CyclicUnit
import RFT31P17Root
import RFT31P17Unit

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P26

open P26Transport (amplitude reciprocalLag power_reciprocal_lags parityEquiv parityAddress
  transform_half_shift transform_odd transform_background_even passes_of_equiv)
open P26Certificate (lagBase signedBeta literalLag17 literalLag26)
open CyclicFibre (unitRow)
open P17 (transform)

/-- Family 26 letter using its zero-based index 25. -/
noncomputable abbrev letter (b : Bool) (u t : ℂ) : Time → ℂ :=
  P26Certificate.letter 25 b u t

/-- Squared Fourier modulus of one strand of family 26. -/
noncomputable abbrev power (b : Bool) (u ω t : ℂ) (k : Time) : ℂ :=
  amplitude (letter b u t) ω k * (starRingEnd ℂ) (amplitude (letter b u t) ω k)

private theorem norm_signed (p : Fin 29) (b : Bool) {u t : ℂ}
    (hu : IsPrimitiveRoot u 3) (ht : ‖t‖ = 1) (j : Time) :
    ‖P26Certificate.letter p b u t j‖ = 1 := by
  rw [P26Certificate.letter, norm_mul, norm_pow, norm_zpow, hu.norm'_eq_one (by decide), ht,
    one_pow, one_zpow, one_mul]

theorem unit_letter (b : Bool) {u t : ℂ} (hu : IsPrimitiveRoot u 3) (ht : ‖t‖ = 1) :
    unitRow (letter b u t) :=
  norm_signed 25 b hu ht

private theorem transform_add (A B : Time → ℂ) (ω : ℂ) (k : Time) :
    transform (fun h => A h + B h) ω k = transform A ω k + transform B ω k := by
  simp only [transform, add_mul, Finset.sum_add_distrib]

private theorem sign_even (k : Time) (he : k.val % 2 = 0) : (-1 : ℂ) ^ k.val = 1 := by
  rw [show k.val = 2 * (k.val / 2) by omega, pow_mul]
  norm_num

private theorem sign_odd (k : Time) (he : k.val % 2 ≠ 0) : (-1 : ℂ) ^ k.val = -1 := by
  rw [show k.val = 2 * (k.val / 2) + 1 by omega, pow_add, pow_mul]
  norm_num

/-- The literal slot-25 power, on each tagged shore, at every original
frequency. No assumption on the phase conductor and no exception at ±1. -/
theorem power_eq (b : Bool) {u ω t : ℂ} (hu : IsPrimitiveRoot u 3)
    (hω : IsPrimitiveRoot ω 26) (ht : ‖t‖ = 1) (k : Time) :
    power b u ω t k = P17.power b u ω t (parityEquiv k) := by
  have htn : t ≠ 0 := by
    intro h
    simp [h] at ht
  let a : Time → ℂ := fun h => (signedBeta b 0 h : ℂ) * (t - t⁻¹)
  have ha (h : Time) : a (-h) = -a h := by
    change (signedBeta b 0 (-h) : ℂ) * (t - t⁻¹) = -((signedBeta b 0 h : ℂ) * (t - t⁻¹))
    rw [(P26Certificate.signedBeta_odd b h).1, Int.cast_neg, neg_mul]
  have H17 : reciprocalLag (P17.letter b u t) = fun h => lagBase h + a h :=
    funext fun h => literalLag17 b h hu htn
  have H26 : reciprocalLag (letter b u t) = fun h => lagBase h + a (h + 13) := by
    funext h
    change (∑ j, P26Certificate.letter 25 b u t (j + h) / P26Certificate.letter 25 b u t j) = _
    rw [literalLag26 b h hu htn, P26Certificate.signedBeta_shift b h]
  change _ = amplitude (P17.letter b u t) ω (parityEquiv k) *
    (starRingEnd ℂ) (amplitude (P17.letter b u t) ω (parityEquiv k))
  rw [power, power_reciprocal_lags _ hω (fun i => P17.unit_product (unit_letter b hu ht i)),
    power_reciprocal_lags _ hω (fun i => P17.unit_product (norm_signed 16 b hu ht i)),
    H26, H17, transform_add, transform_add, transform_half_shift a hω]
  by_cases he : k.val % 2 = 0
  · rw [show parityEquiv k = k from ite_eq_left he, sign_even k he, mul_one]
  · rw [show parityEquiv k = -k from ite_eq_right he, sign_odd k he,
      transform_background_even hω, transform_odd a hω ha]; ring

/-- The archived P17 subset certificate is applied only after proving the
actual order-26 power equality at every original address. -/
theorem passes_all_torsion (b : Bool) {u ω t : ℂ} (hu : IsPrimitiveRoot u 3)
    (hω : IsPrimitiveRoot ω 26) (ht : IsOfFinOrder t) : P17.passes (power b u ω t) := by
  have htn := (IsPrimitiveRoot.orderOf t).norm'_eq_one ht.orderOf_pos.ne'
  exact passes_of_equiv parityEquiv _ _ (power_eq b hu hω htn)
    (P17.signed_all_torsion b u ω t hu hω ht)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P26
