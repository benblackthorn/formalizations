module

import RFT41LogPresentation
public import RFEscapeReadback

public section

open CyclicLocalizationFragment.LogChart renaming inv_unique → same_inverse

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module Filter Topology LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ P.T)

variable (w : I → ℂ) (z : E) (hg : P.α z ≠ 0) (ho : D.Ordinary z)
  (hc : D.omega w z = 0) (hw : ∑ i, w i = 0)

include hg ho hc hw in
theorem regular_iff :
    normal P b w z ≠ 0 ↔ ∑ i ∈ D.R, w i ≠ 0 := by
  have hs := read_radial P b w z hg ho hc hw
  constructor
  · intro hn hh
    rw [hh, zero_add] at hs
    exact mul_ne_zero (radius_ne P z hg ho) hn hs
  · intro hn hh
    rw [hh, mul_zero, add_zero] at hs
    exact hn hs

/-- Exact coordinate-by-coordinate readback of the existing moving
equivalence, not an identification by dimension or support size. -/
theorem moving_readback (hr : ∑ i ∈ D.R, w i ≠ 0) :
    ((movingEquiv P b w hr hw ℂ).symm (chartInput P w z hg ho hc)).val =
      liftRows P b w z := by
  have hs := read_radial P b w z hg ho hc hw
  have hn := (regular_iff P b w z hg ho hc hw).mpr hr
  have hu : normal P b w z * invFrom D w (radius P z) = 1 :=
    (both_units P b w hr (radius P z) (tilt P b z) (denoms P z) hs).2
  have he := same_inverse hu (mul_inv_cancel₀ hn)
  rw [movingEquiv_symm, movingOfOpen_val, read_radius, read_tilt, read_denoms, he]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
