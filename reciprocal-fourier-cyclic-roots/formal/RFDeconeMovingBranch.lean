module

import RFSVBasisConservation
public import RFDeconeMovingNatural

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
open Filter Topology

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T)

/-- Moving chart equations in the polynomial variables. -/
noncomputable abbrev movingPoly (w : I → ℂ) :
    Index I ι → MvPolynomial (Index I ι) ℂ := movingRows P b w MvPolynomial.X

/-- Polynomial variation of the moving system under a weight change. -/
noncomputable abbrev movingSlope (m : I → ℂ) :
    Index I ι → MvPolynomial (Index I ι) ℂ := movingVariation P b m MvPolynomial.X

theorem moving_fixed (m : I → ℂ) (ε : ℂ) :
    fixedRows (poly P b D.w) (movingSlope P b m) ε = movingPoly P b (D.deform m ε) := by
  funext j
  exact (moving_deform (S := MvPolynomial (Index I ι) ℂ) P b m ε MvPolynomial.X j).symm

theorem eval_moving (w : I → ℂ) (z : Index I ι → ℂ) (j : Index I ι) :
    MvPolynomial.eval z (movingPoly P b w j) = movingRows P b w z j := by
  have h := map_moving P b (MvPolynomial.aeval (R := ℂ) z) w MvPolynomial.X j
  have he : (MvPolynomial.aeval (R := ℂ) z) ∘ MvPolynomial.X = z :=
    funext (MvPolynomial.aeval_X z)
  rw [he] at h
  exact h

theorem moving_branch (hk : D.normal P.u P.v ≠ 0) (m : I → ℂ)
    (O : Set (Index I ι → ℂ)) (ho : IsOpen O) (hp : marked P ∈ O) :
    ∃ U : Set (Index I ι → ℂ), IsOpen U ∧ marked P ∈ U ∧ U ⊆ O ∧
      ∀ᶠ ε : ℂ in 𝓝 0, ∃ q ∈ U, (∀ j, movingRows P b (D.deform m ε) q j = 0) ∧
        Module.Finite ℂ (PointFactor (movingPoly P b (D.deform m ε)) q) ∧
        FreeBasis.pointLength (movingPoly P b (D.deform m ε)) q = 1 ∧
        ∀ r ∈ U, (∀ j, movingRows P b (D.deform m ε) r j = 0) → r = q := by
  obtain ⟨U, hu, hpu, hsub, he⟩ := FreeBasis.local_conservation
    (poly P b D.w) (movingSlope P b m) (marked P) O ho hp (poly_zero P b hk)
    (fun z _ hz => poly_only P b z hz hk)
  refine ⟨U, hu, hpu, hsub, ?_⟩
  filter_upwards [he] with ε h
  rw [moving_fixed, stalk_length P b hk] at h
  obtain ⟨Z, hz, hf, hs⟩ := h
  simpa only [eval_moving] using one_point (movingPoly P b (D.deform m ε)) U Z hz hf hs

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
