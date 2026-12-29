module

public import RFT31FamilyTwoLayers
public import RFT31FamilyField
public import RFT31AmplitudeRoot

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.GraphFamily

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {a s : ℕ} {ω : ℂ} {v x w : ZMod n → ℂ}
variable {K : Subfield ℂ}

omit [NeZero n] in
theorem anchor_join (hw : Anchor.compatible K w) (had : lengthType n)
    (h0 : w 0 = 1) (h1 : w (Amplitude.middle n) = (n : ℂ) + 1) : connected K w := by
  have hA : w 0 = ((1 : ℕ) : ℂ) := by simpa only [Nat.cast_one] using h0
  rcases had with ⟨b, hb, hn⟩ | ⟨p, b, hp, ho, hb, hn⟩
  · exact Anchor.prime_power hw Nat.prime_two hb hn hA Nat.prime_two.not_dvd_one
  · have he : n / 2 = p ^ b := by omega
    have hB : w ((p ^ b : ℕ) : ZMod n) = ((n + 1 : ℕ) : ℂ) := by
      rw [Amplitude.middle, he] at h1
      rw [Nat.cast_add, Nat.cast_one]
      exact h1
    have hd : p ∣ n := by rw [hn]; exact dvd_mul_of_dvd_right (dvd_pow_self p hb.ne') 2
    have hu : ¬p ∣ n + 1 := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr h)
    exact two_layers hw hp ho hb hn hA hB hp.not_dvd_one hu Nat.prime_two.not_dvd_one

theorem individual_graph (had : lengthType n) (hω : IsPrimitiveRoot ω n)
    (hv : fixedOrder v (3 ^ (s+1))) (h : Amplitude.anchors ω v) :
    connected (colorField s ω) (profile ω v) :=
  anchor_join (Anchor.individual hω (frequency_mem s ω) (fixed_torsion hv) (profile_mem hv ω))
    had h.1 h.2

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.GraphFamily
