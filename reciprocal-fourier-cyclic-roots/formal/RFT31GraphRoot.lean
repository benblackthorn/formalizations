module

public import RFT31GraphSupport
public import RFT31GraphBlock

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus

variable {n : ℕ} [NeZero n] {ω : ℂ}

/-- The connected graph is that of the *individual* profile, in the field that
contains its coefficients, not necessarily the field of the variable row. -/
theorem no_slopes_of_connected (hω : IsPrimitiveRoot ω n) {K : Subfield ℂ} (hk : ω ∈ K)
    {x : ZMod n → ℂ} (hx : torsion x)
    (hw : ∀ k, profile ω x k ∈ K) (hc : connected K (profile ω x)) : noSlopes x := by
  intro b h0 hb j
  have active (i : ZMod n) : ∃ k, transform ω (sparse x b (b i)) k ≠ 0 := by
    apply nonzero_transform hω (j := i)
    rw [sparse, ite_eq_left rfl]
    exact torsion_ne (hx i)
  obtain ⟨k, hk'⟩ := active 0
  obtain ⟨l, hl⟩ := active j
  have hh := (connected_support hω hk hw hc (sparse_torsion hx b (b 0))
    (active_weights hω hx hb (b 0)) k l).mp hk'
  rw [block_read] at hh hl
  exact (one_level hω hx hb l hl hh).trans h0

/-- Transport from the prescribed profile before applying the obstruction. -/
theorem fixed_no_slopes (hω : IsPrimitiveRoot ω n) {K : Subfield ℂ} (hk : ω ∈ K)
    {w x : ZMod n → ℂ} (hw : ∀ k, w k ∈ K) (hc : connected K w)
    (hx : torsion x) (he : profile ω x = w) : noSlopes x := by
  subst w
  exact no_slopes_of_connected hω hk hx hw hc

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus
