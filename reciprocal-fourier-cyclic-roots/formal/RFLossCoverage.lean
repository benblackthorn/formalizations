module

public import RFLossAtlas

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss

open Module Filter Topology LocalChart Compactness Escape Decone Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}
  (P : Patch L) (a : Plan L w)
  (B : Tubes (centres P a)) {m : I → ℂ}
  (T : ∀ t, LocalPacket P a B m t) (hT : ∀ t, Captures P a t (T t).accept)

/-- At least one local test accepts the point and weights. -/
abbrev Covered (η : I → ℂ) (z : E) : Prop := ∃ t, (T t).accept η z

theorem covered_scale (η : I → ℂ) (z : E) (c : ℂ) (hc : c ≠ 0)
    (h : Covered P a B T η (c • z)) : Covered P a B T η z := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, (T t).invariant η z c hc ht⟩

include hT in
theorem covered_ordinary (H : Hypotheses L w) (u : E) (hu : u ∈ unitCritical L w) :
    ∀ᶠ z in 𝓝 u, ∀ η, Covered P a B T η z := by
  let p : P.Zeros w := ⟨P.readings u, P.original_to_root w H.total hu.2.1 hu.2.2⟩
  have ho : ∀ᶠ z in 𝓝 u, ∀ η, (T (.inl p)).accept η z :=
    hT (.inl p) u hu rfl
  exact ho.mono fun z hz η => ⟨.inl p, hz η⟩

include hT in
theorem covered_boundary (R : Finset I) (ha : Active L w R) :
    BoundaryCover (a R ha) (Covered P a B T) := by
  let r : Boundary L w := ⟨R, ha⟩
  have h : BoundaryCover (a R ha) (T (.inr r)).accept := hT (.inr r)
  obtain ⟨U, hU, he⟩ := h
  exact ⟨U, hU, fun η z hp hr hu hz => ⟨.inr r, he η z hp hr hu hz⟩⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss
