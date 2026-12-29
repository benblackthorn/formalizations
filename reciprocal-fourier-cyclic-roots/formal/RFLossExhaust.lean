module

public import RFLossCoverage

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

/-- All representatives of patch zeros are covered by the local tests. -/
abbrev Exhausts (η : I → ℂ) : Prop :=
  ∀ v ∈ P.Zeros η, Covered P a B T η (P.representative v)

include hT in
theorem exhausts_near (H : Hypotheses L w) (hm : Admissible L w m) :
    ∀ᶠ ε : ℂ in 𝓝[≠] 0, Exhausts P a B T (pencil w m ε) := by
  let : Nonempty I := ⟨P.j⟩
  have e := uniform_projective L (Covered P a B T) (covered_scale P a B T) H a
    (covered_ordinary P a B T hT H) (covered_boundary P a B T hT)
  refine (((pencil_tendsto w m).eventually e).filter_mono nhdsWithin_le_nhds).mono ?_
  intro ε hε v hv
  have ht := moving_total hm H.total ε
  obtain ⟨ho, hc, _⟩ := P.root_to_original _ ht hv
  exact hε _ ⟨ht, ho, hc⟩

/-- Each tagged region accounts for its assigned length on the specified point set. -/
abbrev Parts (η : I → ℂ) (Z : Tag P w → Finset (P.J → ℂ)) : Prop :=
  ∀ t, Account P η (T t).accept (B.region t) (cost P w t) (Z t)

theorem parts_near [Finite (Tag P w)] :
    ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∃ Z, Parts P a B T (pencil w m ε) Z := by
  have he : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ t,
      ∃ Z, Account P (pencil w m ε) (T t).accept (B.region t) (cost P w t) Z :=
    eventually_all.mpr fun t => (T t).exact_near
  exact he.mono fun _ h =>
    ⟨fun t => Classical.choose (h t), fun t => Classical.choose_spec (h t)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss
