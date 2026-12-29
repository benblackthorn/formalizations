module

public import RFDeconeMovingEquiv

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

variable {A : Type*} [CommRing A] [Algebra ℂ A] (f : S →ₐ[ℂ] A)
  (w : I → ℂ) (hr : ∑ i ∈ D.R, w i ≠ 0) (hw : ∑ i, w i = 0)

theorem map_moving (z : Index I ι → S) (j : Index I ι) :
    f (movingRows P b w z j) = movingRows P b w (f ∘ z) j := by
  rcases j with (tag | (k | i))
  · cases tag
    · exact map_radial P b f w (radial z) (coords z) (invs z)
    · change f (normalRow P b w (coords z) (invs z) * guardInv z - 1) = _
      simp only [map_sub, map_mul, map_one, map_normal]; rfl
  · exact map_angle P b f w (radial z) (invs z) k
  · change f (pole P b (radial z) (coords z) i * invs z i - 1) = _
    simp only [map_sub, map_mul, map_one, map_pole]; rfl

/-- Transport a moving solution along a change of coefficient algebra. -/
noncomputable abbrev changeMoving (p : Moving P b w S) : Moving P b w A :=
  ⟨f ∘ p.val, fun j => by rw [← map_moving, p.property, map_zero]⟩

theorem open_natural (p : Moving P b w S) :
    changeChart P b f w (openOfMoving P b w hr p) =
      openOfMoving P b w hr (changeMoving P b f w p) := by
  apply chart_ext P b
  · rw [changeChart_s, openOfMoving_s, openOfMoving_s]; rfl
  · rw [changeChart_t, openOfMoving_t, openOfMoving_t, invFrom, invFrom, map_mul,
      AlgHom.commutes, map_normal]; rfl
  · rw [changeChart_x, openOfMoving_x, openOfMoving_x]; rfl
  · rw [changeChart_d, openOfMoving_d, openOfMoving_d]; rfl

theorem moving_natural (p : Moving P b w S) :
    changeOriginal P f w (movingEquiv P b w hr hw S p) =
      movingEquiv P b w hr hw A (changeMoving P b f w p) := by
  rw [movingEquiv_apply, movingEquiv_apply, original_natural, open_natural]

theorem moving_symm_natural (p : Original P w S) :
    changeMoving P b f w ((movingEquiv P b w hr hw S).symm p) =
      (movingEquiv P b w hr hw A).symm (changeOriginal P f w p) := by
  apply (movingEquiv P b w hr hw A).injective
  rw [← moving_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
