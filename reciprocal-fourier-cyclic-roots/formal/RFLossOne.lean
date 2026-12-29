module

public import RFLossMoving

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss

open Module Filter Topology LocalChart Compactness Escape Decone Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}
  {R : Finset I} (A : Entry L w R)

theorem branch_account (P : Patch L) (η : I → ℂ)
    (ht : ∑ i, η i = 0) (hr : ∑ i ∈ R, η i ≠ 0)
    (O : Set E) (hs : ∀ z (c : ℂ), c ≠ 0 → (c • z ∈ O ↔ z ∈ O))
    (U : Set (Idx A → ℂ)) (hsub : U ⊆ ambientPoint A ⁻¹' O) (h : Branch A η U) :
    ∃ Z : Finset (P.J → ℂ), Account P η (onChart A U) O 1 Z := by
  classical
  obtain ⟨v, hv, he, hf, hone, hu⟩ := h
  obtain ⟨p, hp, hq, _, hn⟩ := simple_image A P η ht hr v he hf hone
  have hu' : chart A η (P.representative p.val) ∈ U := hp.symm ▸ hv
  refine ⟨{p.val}, ?_, ?_, ?_⟩
  · intro y
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨p.property, hu'⟩
    · rintro ⟨hy, hU⟩
      let q : P.Zeros η := ⟨y, hy⟩
      have hq' := chart_of_original A P η ht hr q
      exact congrArg Subtype.val (hq q (hu _ hU hq'))
  · intro y hy
    rw [Finset.mem_singleton] at hy
    rw [hy]
    exact (in_region A P η ht hr p hs).mp (hsub hu')
  · rw [Finset.sum_singleton]
    exact hn

theorem chart_invariant (U : Set (Idx A → ℂ)) (η : I → ℂ)
    (z : E) (c : ℂ) (hc : c ≠ 0) :
    onChart A U η (c • z) → onChart A U η z := by
  intro h
  change liftRows A.P (basisAt A) η (c • z) ∈ U at h
  rw [scale_lift _ _ _ _ _ hc] at h
  exact h

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss
