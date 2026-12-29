module

public import RFDeconeMovingMaps

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

variable (w : I → ℂ) (hr : ∑ i ∈ D.R, w i ≠ 0) (hw : ∑ i, w i = 0)

/-- Bijection between roots of the moving system and original normalized solutions. -/
noncomputable def movingEquiv (A : Type*) [CommRing A] [Algebra ℂ A] :
    Moving P b w A ≃ Original P w A :=
  Equiv.trans
    (⟨openOfMoving P b w hr, movingOfOpen P b w hr,
      moving_open P b w hr, open_moving P b w hr⟩ : Moving P b w A ≃ OpenChart P b w A)
    (ordinaryEquiv P b w hw A)

theorem movingEquiv_apply (p : Moving P b w S) :
    movingEquiv P b w hr hw S p = toOriginal P b w hw (openOfMoving P b w hr p) := by
  exact ordinaryEquiv_apply P b w hw (openOfMoving P b w hr p)

theorem movingEquiv_symm (p : Original P w S) :
    (movingEquiv P b w hr hw S).symm p = movingOfOpen P b w hr (toChart P b w hw p) := by
  exact congrArg (movingOfOpen P b w hr) (ordinaryEquiv_symm P b w hw p)

theorem moving_z (p : Moving P b w S) (L : Module.Dual ℂ E) :
    (movingEquiv P b w hr hw S p).z L =
      algebraMap ℂ S (L P.u) + radial p.val *
        (algebraMap ℂ S (L P.v) + turn P b (coords p.val) L) := by
  rw [movingEquiv_apply, toOriginal_z, openOfMoving_s, openOfMoving_x, point_apply]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
