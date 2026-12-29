module

public import RFEscapeActual
import Mathlib.LinearAlgebra.Dimension.Free

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module Filter Topology LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ P.T)
  {Λ : Type*} {l : Filter Λ} {η : Λ → I → ℂ} {z : Λ → E}

/-- Every approaching solution is eventually on the moving open.
In particular W=0 throughout a net is impossible. -/
theorem eventually_moving (h : Approach D.ell D.w P.u l η z)
    (ht : ∀ᶠ k in l, ∑ i, η k i = 0) (hk : D.normal P.u P.v ≠ 0) :
    ∀ᶠ k in l, P.α (z k) ≠ 0 ∧ (∑ i ∈ D.R, η k i) ≠ 0 ∧
      ∀ j, movingRows P b (η k) (liftRows P b (η k) (z k)) j = 0 := by
  have hα : P.α P.u ≠ 0 := by rw [P.unit]; exact one_ne_zero
  have hg := (h.point P.α).eventually_ne hα
  have hn := (normal_limit P b h).eventually_ne hk
  refine (((h.solution.and ht).and hg).and hn).mono ?_
  rintro k ⟨⟨⟨⟨ho, hc⟩, hw⟩, ha⟩, he⟩
  have hr := (regular_iff P b (η k) (z k) ha ho hc hw).mp he
  refine ⟨ha, hr, ?_⟩
  rw [← moving_readback P b (η k) (z k) ha ho hc hw hr]
  exact ((movingEquiv P b (η k) hr hw ℂ).symm (chartInput P (η k) (z k) ha ho hc)).property

theorem capture (h : Approach D.ell D.w P.u l η z)
    (ht : ∀ᶠ k in l, ∑ i, η k i = 0) (hk : D.normal P.u P.v ≠ 0)
    (U : Set (Index I ι → ℂ)) (hU : U ∈ 𝓝 (marked P)) :
    ∀ᶠ k in l, (∑ i ∈ D.R, η k i) ≠ 0 ∧ liftRows P b (η k) (z k) ∈ U ∧
      ∀ j, movingRows P b (η k) (liftRows P b (η k) (z k)) j = 0 := by
  have hm := eventually_moving P b h ht hk
  have hu := (lift_limit P b h hk).eventually (show ∀ᶠ q in 𝓝 (marked P), q ∈ U from hU)
  exact (hm.and hu).mono fun _ a => ⟨a.1.2.1, a.2, a.1.2.2⟩

theorem no_special_escape [l.NeBot] (h : Approach D.ell D.w P.u l (fun _ => D.w) z)
    (hk : D.normal P.u P.v ≠ 0) : False := by
  let c := Module.finBasis ℂ P.T
  have hm := eventually_moving P c h (Eventually.of_forall fun _ => D.total) hk
  obtain ⟨_, _, hn, _⟩ := hm.exists
  exact hn D.balance

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
