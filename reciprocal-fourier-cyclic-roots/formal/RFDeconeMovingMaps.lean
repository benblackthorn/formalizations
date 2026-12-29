module

import RFT41LogPresentation
public import RFDeconeHyperbola

public section

open CyclicLocalizationFragment.LogChart renaming inv_unique → same_inverse

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

variable (w : I → ℂ) (hr : ∑ i ∈ D.R, w i ≠ 0)

/-- Recover open chart data from a zero of the moving equations. -/
@[expose] noncomputable def openOfMoving (p : Moving P b w S) : OpenChart P b w S where
  s := radial p.val
  t := invFrom D w (normalRow P b w (coords p.val) (invs p.val))
  x := coords p.val
  d := invs p.val
  unit := (both_units P b w hr _ _ _ ((moving_iff P b w _).mp p.property).1).1
  regular := ((moving_iff P b w _).mp p.property).2.2.2
  first := ((moving_iff P b w _).mp p.property).1
  other := ((moving_iff P b w _).mp p.property).2.2.1

theorem openOfMoving_s (p : Moving P b w S) :
    (openOfMoving P b w hr p).s = radial p.val := rfl

theorem openOfMoving_t (p : Moving P b w S) :
    (openOfMoving P b w hr p).t =
      invFrom D w (normalRow P b w (coords p.val) (invs p.val)) := rfl

theorem openOfMoving_x (p : Moving P b w S) :
    (openOfMoving P b w hr p).x = coords p.val := rfl

theorem openOfMoving_d (p : Moving P b w S) :
    (openOfMoving P b w hr p).d = invs p.val := rfl

/-- Encode open chart data as a zero of the moving system. -/
@[expose] noncomputable def movingOfOpen (p : OpenChart P b w S) : Moving P b w S :=
  ⟨pack p.s (invFrom D w p.s) p.x p.d, (moving_iff P b w _).mpr
    ⟨p.first, (both_units P b w hr _ _ _ p.first).2, p.other, p.regular⟩⟩

theorem movingOfOpen_val (p : OpenChart P b w S) :
    (movingOfOpen P b w hr p).val = pack p.s (invFrom D w p.s) p.x p.d := rfl

theorem open_moving (p : OpenChart P b w S) :
    openOfMoving P b w hr (movingOfOpen P b w hr p) = p := by
  apply chart_ext P b
  · rfl
  · exact same_inverse (both_units P b w hr _ _ _ p.first).1 p.unit
  · rfl
  · rfl

theorem moving_open (p : Moving P b w S) :
    movingOfOpen P b w hr (openOfMoving P b w hr p) = p := by
  obtain ⟨h, hg, _, _⟩ := (moving_iff P b w _).mp p.property
  have he := same_inverse (both_units P b w hr _ _ _ h).2 hg
  apply Subtype.ext
  rw [movingOfOpen_val, openOfMoving_s, openOfMoving_x, openOfMoving_d, he, pack_read]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
