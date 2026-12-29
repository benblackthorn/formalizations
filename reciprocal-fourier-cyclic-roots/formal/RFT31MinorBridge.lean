module

public import RFT31MinorExponent
public import RFT31IncidenceOriginal

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {ω : ℂ} {x v : ZMod n → ℂ} {d C : ℕ}

theorem actual_certificate (hv : fixedOrder v C) (hx : torsion x) (h0 : x 0 = 1)
    (hr : relation x v d) (hs : noSlopes x) : certificate x d C := by
  obtain ⟨F⟩ := frame_exists n
  have sep := row_separates F hx hv hr hs
  obtain ⟨r, hp, hb, hpow⟩ := common_exponent sep (fun t => row_mixed F t)
    (labelPower F x hx (multiplier n d C)) (fun t => row_power F hx h0 hv t)
  exact ⟨r, hp, hb, original_labels F hx h0 _ _ hpow⟩

omit [NeZero n] in
theorem common_order (hc : 0 < C) (h : certificate x d C) :
    ∃ r : ℕ, 0 < r ∧ r ≤ 2 ^ (n - 1) ∧ 0 < orderOf x ∧
      orderOf x ∣ multiplier n d C * r := by
  obtain ⟨r, hr, hb, hh⟩ := h
  have he : x ^ (multiplier n d C * r) = 1 := by
    funext j
    rw [Pi.pow_apply]
    exact hh j
  have hd := orderOf_dvd_of_pow_eq_one he
  exact ⟨r, hr, hb, Nat.pos_of_dvd_of_pos hd (Nat.mul_pos (multiplier_pos n d C hc) hr), hd⟩

omit [NeZero n] in
theorem numerical_bound (hc : 0 < C) (h : certificate x d C) :
    0 < orderOf x ∧ orderOf x ≤ multiplier n d C * 2 ^ (n - 1) := by
  obtain ⟨r, hr, hb, hp, hd⟩ := common_order hc h
  exact ⟨hp, (Nat.le_of_dvd (Nat.mul_pos (multiplier_pos n d C hc) hr) hd).trans
    (Nat.mul_le_mul_left _ hb)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
