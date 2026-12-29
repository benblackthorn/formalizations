module

public import RFEscapeEntry

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module Filter Topology LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E)
  {Λ : Type*} {l : Filter Λ} {w : I → ℂ} {η : Λ → I → ℂ}
  {u : E} {z : Λ → E}
  {R : Finset I} (A : Entry L w R) {ι : Type*} [Fintype ι] (b : Basis ι ℂ A.P.T)

theorem entry_capture (h : Approach L w u l η z) (hu : u ≠ 0) (hr : Incident L u R)
    (ht : ∀ᶠ k in l, ∑ i, η k i = 0) (U : Set (Index I ι → ℂ))
    (hU : U ∈ 𝓝 (marked A.P)) :
    ∀ᶠ k in l, (∑ i ∈ R, η k i) ≠ 0 ∧ liftRows A.P b (η k) (z k) ∈ U ∧
      ∀ j, movingRows A.P b (η k) (liftRows A.P b (η k) (z k)) j = 0 := by
  obtain ⟨c, hc, hv⟩ := entry_net L A h hu hr
  have he := capture A.P b hv ht A.normal_ne U hU
  refine he.mono fun k hk => ?_
  rwa [A.support, scale_lift A.P b (η k) (z k) c hc] at hk

include A in
theorem entry_forbids_special [l.NeBot] (h : Approach L w u l (fun _ => w) z)
    (hu : u ≠ 0) (hr : Incident L u R) : False := by
  obtain ⟨c, _, hv⟩ := entry_net L A h hu hr
  have hs : Approach A.D.ell A.D.w A.P.u l (fun _ => A.D.w) (fun k => c • z k) := by
    rw [A.weights] at hv ⊢
    exact hv
  exact no_special_escape A.P hs A.normal_ne

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
