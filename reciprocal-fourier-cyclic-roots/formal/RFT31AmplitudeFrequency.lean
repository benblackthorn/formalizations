module

public import RFT31AmplitudeStatement
public import RFT31IncidenceLags

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Amplitude

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {a s : ℕ} {ρ u ω : ℂ} {v x : ZMod n → ℂ}

omit [NeZero n] in
theorem even_length (ha : n + 1 = 3 ^ a) : n = n / 2 * 2 := by
  have h : (3 : ℕ)^a % 2 = 1 := by rw [Nat.pow_mod]; simp
  omega

theorem midpoint_nonzero (hn : n = n / 2 * 2) : middle n ≠ 0 := by
  have hp := NeZero.pos n
  have hh : (middle n).val = n / 2 := ZMod.val_natCast_of_lt (by omega)
  intro he
  rw [he, ZMod.val_zero] at hh
  omega

theorem midpoint_phase (hω : IsPrimitiveRoot ω n) (hn : n = n / 2 * 2) :
    ω ^ (middle n).val = -1 := by
  have hp := NeZero.pos n
  have hh : (middle n).val = n / 2 := ZMod.val_natCast_of_lt (by omega)
  rw [hh]
  exact (IsPrimitiveRoot.pow hp hω hn).eq_neg_one_of_two_right

theorem zero_value (hω : IsPrimitiveRoot ω n) (hv : torsion v) :
    profile ω v 0 = mass (ordinary v) := by
  rw [profile_eq hω hv]
  simp [energy, transform, character, mass, ordinary]

theorem middle_value (hω : IsPrimitiveRoot ω n) (hn : n = n / 2 * 2) (hv : torsion v) :
    profile ω v (middle n) = mass (alternating v) := by
  rw [profile_eq hω hv]
  simp only [energy, transform, character, midpoint_phase hω hn, mass, alternating]

omit [NeZero n] in
theorem cast_length (ha : n + 1 = 3 ^ a) : (n : ℂ) + 1 = 3 ^ a := by
  have hh := congrArg (Nat.cast : ℕ → ℂ) ha
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hh

theorem powers (ha : n + 1 = 3 ^ a) (hv : torsion v) (hx : torsion x)
    (hm : mating v x) :
    mass (ordinary v) + mass (ordinary x) = 2 ∧
    mass (alternating v) + mass (alternating x) = 2 * 3 ^ a := by
  have hω := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have hn := even_length ha
  have h := opposite_profile hω hx hv hm
  constructor
  · rw [← zero_value hω hv, ← zero_value hω hx, h, opposite, pooled, ite_eq_left rfl]
    ring
  · rw [← middle_value hω hn hv, ← middle_value hω hn hx, h, opposite,
      pooled, ite_eq_right (midpoint_nonzero hn), cast_length ha]
    ring

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Amplitude
