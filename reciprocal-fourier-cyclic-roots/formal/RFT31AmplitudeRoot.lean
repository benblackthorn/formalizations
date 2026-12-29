module

public import RFT31AmplitudeNegative
public import RFT31AmplitudeOrientation
public import RFT31CubeSign

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Amplitude

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {a s : ℕ} {ρ u ω : ℂ} {v x : ZMod n → ℂ}

theorem with_generator (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) (hp : 0 < a)
    (ha : n + 1 = 3 ^ a) (hu : IsPrimitiveRoot u 3)
    (hv : fixedOrder v (3 ^ (s+1))) (hx : fixedOrder x (3 ^ (s+1))) (hm : mating v x) :
    conclusion s a v u ∧ conclusion s a x u := by
  obtain ⟨he, hf⟩ := powers ha (fixed_torsion hv) (fixed_torsion hx) hm
  obtain ⟨cv, cx, sv, sx, dv, dx, rv, rx⟩ := Diagonal.descent s a ρ
    (ordinary v) (ordinary x) (alternating v) (alternating x) hρ
    (ordinary_mem hρ hv) (ordinary_mem hρ hx) (alternating_mem hρ hv)
    (alternating_mem hρ hx) he hf (even_cut hρ hv) (even_cut hρ hx)
  exact ⟨⟨negative hρ hp ha hv cv, orient hρ hu rv, sv, dv⟩,
    ⟨negative hρ hp ha hx cx, orient hρ hu rx, sx, dx⟩⟩

/-- The generator of the color order and the Fourier primitive root
used internally in the proof do not appear in the statement. -/
theorem signed_pair : amplitudeLaw := by
  intro n hn s a v x u hp ha hu hv hx hm
  exact with_generator (Complex.isPrimitiveRoot_exp _ hv.1.ne') hp ha hu hv hx hm

theorem readback (hω : IsPrimitiveRoot ω n) (ha : n + 1 = 3 ^ a)
    (hv : fixedOrder v (3 ^ (s+1))) (h : conclusion s a v u) : anchors ω v := by
  obtain ⟨_, _, hs, hd⟩ := h
  exact ⟨(zero_value hω (fixed_torsion hv)).trans hs,
    (middle_value hω (even_length ha) (fixed_torsion hv)).trans
      (hd.trans (cast_length ha).symm)⟩

theorem anchor_pair : anchorLaw := by
  intro n hn s a v x ω hp ha hω hv hx hm
  obtain ⟨fv, fx⟩ := signed_pair n s a v x _
    hp ha (Complex.isPrimitiveRoot_exp 3 (by decide)) hv hx hm
  exact ⟨readback hω ha hv fv, readback hω ha hx fx⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Amplitude
