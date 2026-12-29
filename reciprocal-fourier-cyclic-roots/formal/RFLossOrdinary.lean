module

public import RFLossPacket

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss

open Module Filter Topology LocalChart Compactness Escape Decone Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}
  (P : Patch L) (a : Plan L w)
  (B : Tubes (centres P a)) {m : I → ℂ} (H : Hypotheses L w) (hm : Admissible L w m)

/-- Patch coordinates whose representatives lie in the region of one interior point. -/
noncomputable abbrev inside (p : P.Zeros w) : Set (P.J → ℂ) :=
  P.representative ⁻¹' B.region (.inl p)

theorem inside_isolates (p : P.Zeros w) (v : P.J → ℂ)
    (h : v ∈ inside P a B p) (hv : v ∈ P.Zeros w) : v = p.val := by
  let q : P.Zeros w := ⟨v, hv⟩
  have he : Sum.inl q = (Sum.inl p : Tag P w) :=
    B.unique (.inl q) (.inl p) _ (B.centre_mem (.inl q)) h
  exact congrArg Subtype.val (Sum.inl.inj he)

include H hm in
theorem ordinary_packet (p : P.Zeros w) :
    ∃ T : LocalPacket P a B m (.inl p), Captures P a (.inl p) T.accept := by
  have ho : IsOpen (inside P a B p) := (B.open_region (.inl p)).preimage P.rep_continuous
  have hp : p.val ∈ inside P a B p := B.centre_mem (.inl p)
  obtain ⟨U, hu, hpu, hsub, he⟩ := P.ordinary_length w m p (inside P a B p)
    ho hp (inside_isolates P a B p)
  let test : Test I E := fun _ z => P.readings z ∈ U
  refine ⟨⟨test, ?_, ?_⟩, ?_⟩
  · intro η z c hc h
    change P.readings (c • z) ∈ U at h
    rw [P.readings_scale _ c hc] at h
    exact h
  · refine (he.filter_mono nhdsWithin_le_nhds).mono ?_
    intro ε hε
    obtain ⟨Z, hz, _, hs⟩ := hε
    refine ⟨Z, ?_, fun v hv => hsub ((hz v).mp hv).1, hs⟩
    intro v
    rw [hz, and_comm]
    apply and_congr_right
    intro hv
    change v ∈ U ↔ P.readings (P.representative v) ∈ U
    rw [(P.root_to_original _ (moving_total hm H.total ε) hv).2.2]
  · intro u h heq
    have hc : ∀ᶠ z in 𝓝 u, P.readings z ∈ U :=
      (P.readings_continuous h.2.1).eventually
        (show ∀ᶠ q in 𝓝 (P.readings u), q ∈ U from hu.mem_nhds (heq.symm ▸ hpu))
    exact hc.mono fun _ h' _ => h'

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss
