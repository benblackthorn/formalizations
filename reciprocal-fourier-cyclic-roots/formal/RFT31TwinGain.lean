module

public import RFT31TwinClosed
public import RFT31TwinRows
public import Mathlib.Topology.Order.Compact

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Twin

open BoundaryFibre

variable {I K : Type} [Fintype I] [Fintype K]
  {A B : K → I → ℂ} {w : K → ℂ} {o : I} {x : I → ℂ}
  {k l : K} {q : Slots I}

omit [Fintype K] in
theorem denomPos (hw : w k ≠ 0) (hs : separates A B w o k l)
    (hq : q ∈ joint A B w o) : 0 < denom A B k l q := by
  suffices read A q.1 l ≠ 0 ∨ read B q.2 k ≠ 0 by
    rcases this with h|h
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr h) (norm_nonneg _)
    · exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr h)
  by_cases hr : radial o q = 0
  · exact hs q hq hr
  right
  intro he
  have hz := hq.2.2.2 k
  rw [he,mul_zero] at hz
  exact (mul_ne_zero hr hw) hz.symm

omit [Fintype K] in
theorem gainContinuous (hw : w k ≠ 0) (hs : separates A B w o k l) :
    ContinuousOn (gain A B w k l) (joint A B w o) := by
  have ha (j : K) : Continuous (fun p : Slots I => ‖read A p.1 j‖) :=
    ((readContinuous A j).comp continuous_fst).norm
  have hb (j : K) : Continuous (fun p : Slots I => ‖read B p.2 j‖) :=
    ((readContinuous B j).comp continuous_snd).norm
  have hc (t : ℝ) : Continuous (fun _ : Slots I => t) := continuous_const
  have hn := ((ha k).mul (hc ‖w l‖)).add ((hb l).mul (hc ‖w k‖))
  exact hn.continuousOn.div₀ ((ha l).add (hb k)).continuousOn
    (fun _ h => (denomPos hw hs h).ne')

omit [Fintype K] in
theorem gainRead (hx : x ∈ fibre A B w o) (c d : ℂ)
    (hv : 0 < denom A B k l (c • x,d • inverse x)) :
    gain A B w k l (c • x,d • inverse x) = ‖mixed A B k l x‖ := by
  apply (div_eq_iff hv.ne').mpr
  rw [← hx.2.2 l,← hx.2.2 k]
  simp only [denom,mixed,profile,read_scale,norm_mul]
  ring

omit [Fintype K] in
theorem uniformBound (hw : w k ≠ 0) (hs : separates A B w o k l) :
    ∃ R : ℝ, ∀ x ∈ fibre A B w o, ‖mixed A B k l x‖ ≤ R := by
  obtain ⟨R,hR⟩ := (jointCompact A B w o).bddAbove_image (gainContinuous hw hs)
  refine ⟨R,?_⟩
  intro x hx
  obtain ⟨c,d,_,_,hq⟩ := lift hx
  exact hR ⟨_,hq,gainRead hx c d (denomPos hw hs hq)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Twin
