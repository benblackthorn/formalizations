module

public import RFT31MinorRoot

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {ω : ℂ} {x v : ZMod n → ℂ} {d C : ℕ}

/-- Reconnect the lag presentation to the two factors in the reciprocal torus. -/
theorem reciprocal (hω : IsPrimitiveRoot ω n) (hx : torsion x) (k : ZMod n) :
    profile ω x k =
      (∑ j, character ω k j * x j) *
      (∑ j, (starRingEnd ℂ) (character ω k j) * (x j)⁻¹) := by
  rw [profile_eq hω hx]
  simp only [energy, transform, map_sum, map_mul, fun j => torsion_star (hx j)]

/-- With an actual mate, its individual profile is precisely the target.
The reverse direction recovers every original nonzero lag. -/
theorem mate_equal (hω : IsPrimitiveRoot ω n) (hv : torsion v)
    (hx : torsion x) (hp : mating v x) : mateFibre v = equalFibre ω x := by
  ext z
  constructor
  · rintro ⟨h0, hz, hm⟩
    exact ⟨h0, hz, (opposite_profile hω hz hv hm).trans (opposite_profile hω hx hv hp).symm⟩
  · rintro ⟨h0, hz, he⟩
    have hh : lag z = lag x := transform_injective hω he
    refine ⟨h0, hz, ?_⟩
    intro j hj
    rw [hh]
    exact hp j hj

theorem from_known_opposite (hω : IsPrimitiveRoot ω n) {K : Subfield ℂ} (hk : ω ∈ K)
    (hv : torsion v) (hx : fixedOrder x C) (hp : mating v x)
    (hw : ∀ k, profile ω x k ∈ K) (hc : connected K (profile ω x)) :
    controlled (mateFibre v) 0 C := by
  rw [mate_equal hω hv (fixed_torsion hx) hp]
  exact (bound n ω K x C hω hk hx hw).1 hc

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
