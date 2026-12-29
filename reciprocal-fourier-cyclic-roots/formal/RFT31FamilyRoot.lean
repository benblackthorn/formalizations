module

public import RFT31FamilyConnect
public import RFT31MinorPair

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.GraphFamily

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {a s : ℕ} {ω : ℂ} {v x w : ZMod n → ℂ}
variable {K : Subfield ℂ}

/-- Both actual opposite graphs agree with the other individual profile,
and both equal-fibre comparisons use the reference alphabet exponent. -/
theorem graphs : pairedGraphs := by
  intro n hn s a v x ω hp ha had hω hv hx hm
  obtain ⟨av, ax⟩ := Amplitude.anchor_pair n s a v x ω hp ha hω hv hx hm
  have cv := individual_graph had hω hv av
  have cx := individual_graph had hω hx ax
  have hr : mating x v := by
    intro h hh
    rw [add_comm]
    exact hm h hh
  have go : connected (colorField s ω) (opposite ω v) := by
    rw [← opposite_profile hω (fixed_torsion hx) (fixed_torsion hv) hm]
    exact cx
  have gr : connected (colorField s ω) (opposite ω x) := by
    rw [← opposite_profile hω (fixed_torsion hv) (fixed_torsion hx) hr]
    exact cv
  have bv := from_known_opposite hω (frequency_mem s ω)
    (fixed_torsion hv) hx hm (profile_mem hx ω) cx
  have bx := from_known_opposite hω (frequency_mem s ω)
    (fixed_torsion hx) hv hr (profile_mem hv ω) cv
  exact ⟨⟨cv, go, bv⟩, ⟨cx, gr, bx⟩⟩

theorem all_orders : pairedBound := by
  intro n hn s a v x hp ha had hv hx hm
  obtain ⟨cv, cx⟩ :=
    graphs n s a v x _ hp ha had (Complex.isPrimitiveRoot_exp n (NeZero.ne n)) hv hx hm
  exact ⟨cv.2.2, cx.2.2⟩

theorem length_26 (s : ℕ) (v x : ZMod 26 → ℂ)
    (hv : fixedOrder v (3 ^ (s+1))) (hx : fixedOrder x (3 ^ (s+1))) (hm : mating v x) :
    controlled (mateFibre v) 0 (3 ^ (s+1)) ∧ controlled (mateFibre x) 0 (3 ^ (s+1)) :=
  all_orders 26 s 3 v x (by decide) (by decide)
    (Or.inr ⟨13, 1, by decide, by decide, by decide, by decide⟩) hv hx hm

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.GraphFamily
