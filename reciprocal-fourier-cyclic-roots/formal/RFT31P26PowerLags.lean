module

public import RFT31P17Spectrum
import RFT31P17Readback
import RFT31RigidSigns

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P26Transport

open P17 (transform)

/-- Fourier amplitude of an arbitrary complex time word. -/
noncomputable abbrev amplitude (X : Time → ℂ) (ω : ℂ) (k : Time) :=
  ∑ j : Time, X j * (ω ^ k.val) ^ j.val

/-- Sum of the ratios under the indicated cyclic shift. -/
noncomputable abbrev reciprocalLag (X : Time → ℂ) (h : Time) :=
  ∑ i : Time, X (i + h) / X i

/-- The actual positive-sign power, not a rearranged list of magnitudes. -/
theorem power_reciprocal_lags (X : Time → ℂ) {ω : ℂ} (hω : IsPrimitiveRoot ω 26)
    (hX : ∀ i, X i * (starRingEnd ℂ) (X i) = 1) (k : Time) :
    amplitude X ω k * (starRingEnd ℂ) (amplitude X ω k) =
      transform (reciprocalLag X) ω k := by
  have hk : (ω ^ k.val) ^ 26 = 1 := by
    rw [RigidTrace.exchange, hω.pow_eq_one, one_pow]
  have hi (i : Time) : (ω ^ k.val) ^ i.val * (ω ^ (26 - k.val)) ^ i.val = 1 := by
    rw [← mul_pow, ← pow_add, Nat.add_sub_of_le k.val_lt.le, hω.pow_eq_one, one_pow]
  have hconj (i : Time) : (starRingEnd ℂ) (X i) = (X i)⁻¹ := by
    have hn : X i ≠ 0 := by
      intro hz
      simpa [hz] using hX i
    apply mul_left_cancel₀ hn
    rw [hX i, mul_inv_cancel₀ hn]
  calc
    _ = ∑ i : Time, ∑ j : Time,
        X j * (ω ^ k.val) ^ j.val * ((X i)⁻¹ * (ω ^ (26 - k.val)) ^ i.val) := by
      simp only [amplitude, map_sum, map_mul, map_pow, hconj,
        show (starRingEnd ℂ) ω ^ k.val = ω ^ (26 - k.val) by
          rw [← map_pow, P17.conjugate_time hω k]]
      rw [Finset.mul_sum]
      simp only [Finset.sum_mul]
    _ = ∑ i : Time, ∑ h : Time, (X (i + h) / X i) * (ω ^ k.val) ^ h.val := by
      refine Finset.sum_congr rfl ?_
      intro i _
      symm
      refine Fintype.sum_equiv (Equiv.addLeft i) _ _ ?_
      intro h
      change _ = X (i + h) * (ω ^ k.val) ^ (i + h).val *
        ((X i)⁻¹ * (ω ^ (26 - k.val)) ^ i.val)
      rw [RigidTrace.periodic_add hk]
      calc
        _ = (X (i + h) / X i) * (ω ^ k.val) ^ h.val *
            ((ω ^ k.val) ^ i.val * (ω ^ (26 - k.val)) ^ i.val) := by rw [hi, mul_one]
        _ = _ := by rw [div_eq_mul_inv]; ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [transform, reciprocalLag, Finset.sum_mul]

/-- Translation of the lag coefficient by 13 gives the literal Fourier sign. -/
theorem transform_half_shift (a : Time → ℂ) {ω : ℂ} (hω : IsPrimitiveRoot ω 26)
    (k : Time) :
    transform (fun h => a (h + 13)) ω k = transform a ω k * (-1 : ℂ) ^ k.val := by
  have hk : (ω ^ k.val) ^ 26 = 1 := by
    rw [RigidTrace.exchange, hω.pow_eq_one, one_pow]
  have hsign : (ω ^ k.val) ^ 13 = (-1 : ℂ) ^ k.val := by
    rw [RigidTrace.exchange, RigidTrace.half_root hω]
  have hsquare : (ω ^ k.val) ^ 13 * (ω ^ k.val) ^ 13 = 1 := by
    rw [← pow_add]
    exact hk
  rw [← hsign]
  change (∑ h : Time, a (h + 13) * (ω ^ k.val) ^ h.val) =
    (∑ h : Time, a h * (ω ^ k.val) ^ h.val) * (ω ^ k.val) ^ 13
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.addLeft (13 : Time)) _ _ ?_
  intro h
  change a (h + 13) * (ω ^ k.val) ^ h.val =
    a (13 + h) * (ω ^ k.val) ^ (13 + h).val * (ω ^ k.val) ^ 13
  rw [add_comm h (13 : Time), RigidTrace.periodic_add hk, show (13 : Time).val = 13 by rfl]
  symm
  calc
    _ = a (13 + h) * (ω ^ k.val) ^ h.val *
        ((ω ^ k.val) ^ 13 * (ω ^ k.val) ^ 13) := by ring
    _ = _ := by rw [hsquare, mul_one]

private theorem character_reflection {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (k h : Time) :
    (ω ^ (-k).val) ^ h.val = (ω ^ k.val) ^ (-h).val := by
  have periodic (u : Time) : (ω ^ u.val) ^ 26 = 1 := by
    rw [RigidTrace.exchange, hω.pow_eq_one, one_pow]
  have cancel (u v : Time) : (ω ^ u.val) ^ v.val * (ω ^ u.val) ^ (-v).val = 1 := by
    rw [← RigidTrace.periodic_add (periodic u), add_neg_cancel, ZMod.val_zero, pow_zero]
  have hpos : (ω ^ k.val) ^ h.val = (ω ^ h.val) ^ k.val := by
    rw [RigidTrace.exchange]
  have hneg : (ω ^ (-k).val) ^ h.val = (ω ^ h.val) ^ (-k).val := by
    rw [RigidTrace.exchange]
  apply mul_left_cancel₀ (pow_ne_zero h.val (pow_ne_zero k.val (hω.ne_zero (by decide))))
  calc
    _ = 1 := by rw [hneg, hpos, cancel h k]
    _ = _ := (cancel k h).symm

/-- Frequency negation equals lag negation, without changing the label set. -/
theorem transform_reflection (a : Time → ℂ) {ω : ℂ} (hω : IsPrimitiveRoot ω 26)
    (k : Time) :
    transform a ω (-k) = transform (fun h => a (-h)) ω k := by
  let e : Time ≃ Time :=
    ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
  change (∑ h : Time, a h * (ω ^ (-k).val) ^ h.val) =
    ∑ h : Time, a (-h) * (ω ^ k.val) ^ h.val
  refine Fintype.sum_equiv e _ _ ?_
  intro h
  change a h * (ω ^ (-k).val) ^ h.val = a (-(-h)) * (ω ^ k.val) ^ (-h).val
  rw [neg_neg, character_reflection hω k h]

theorem transform_odd (a : Time → ℂ) {ω : ℂ} (hω : IsPrimitiveRoot ω 26)
    (ha : ∀ h, a (-h) = -a h) (k : Time) :
    transform a ω (-k) = -transform a ω k := by
  rw [transform_reflection a hω k]
  simp only [transform, ha, neg_mul, Finset.sum_neg_distrib]

theorem transform_even (a : Time → ℂ) {ω : ℂ} (hω : IsPrimitiveRoot ω 26)
    (ha : ∀ h, a (-h) = a h) (k : Time) :
    transform a ω (-k) = transform a ω k := by
  rw [transform_reflection a hω k]
  simp only [transform, ha]

/-- The zero-versus-nonzero constant lag background is even. -/
theorem transform_background_even {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (k : Time) :
    transform (fun h => if h = 0 then 26 else -1) ω (-k) =
      transform (fun h => if h = 0 then 26 else -1) ω k := by
  apply transform_even _ hω _ k
  intro h
  simp

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P26Transport
end
