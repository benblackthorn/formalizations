module

public import RFCompactAtlas
import Mathlib.Topology.NhdsWithin

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness

open Module Filter Topology Escape LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E) {w : I → ℂ}

variable (P : (I → ℂ) → E → Prop)

theorem in_sphere (H : Hypotheses L w) (a : Plan L w)
    (ho : ∀ u ∈ unitCritical L w, ∀ᶠ z in 𝓝 u, ∀ η, P η z)
    (hb : ∀ R ha, BoundaryCover (a R ha) P) (u : E) (hu : u ∈ unitSet E) :
    ∀ᶠ p in 𝓝 (w, u), p ∈ eligible L → P p.1 p.2 := by
  rw [← eventually_nhdsWithin_iff]
  let l := 𝓝[eligible L] (w, u)
  by_cases hl : l.NeBot
  · let : l.NeBot := hl
    have he : ∀ᶠ p in l, p ∈ eligible L := self_mem_nhdsWithin
    have hs : Tendsto Prod.snd l (𝓝 u) := continuous_snd.continuousWithinAt.tendsto
    have h : Approach L w u l Prod.fst Prod.snd := of_norm L
      continuous_fst.continuousWithinAt.tendsto hs (he.mono fun _ h' => h'.2)
    rcases alternatives L H (unit_ne hu) h with hh | ⟨R, hr, ha⟩
    · exact (hs.eventually (ho u ⟨hu, hh⟩)).mono fun p hp => hp p.1
    · exact in_boundary (a R ha) (unit_ne hu) hr (hb R ha)
  · have he : l = ⊥ := not_neBot.mp hl
    change ∀ᶠ p in l, P p.1 p.2
    rw [he]
    exact eventually_bot

/-- One open set of weights works simultaneously for all directions. -/
theorem uniform_sphere (H : Hypotheses L w) (a : Plan L w)
    (ho : ∀ u ∈ unitCritical L w, ∀ᶠ z in 𝓝 u, ∀ η, P η z)
    (hb : ∀ R ha, BoundaryCover (a R ha) P) :
    ∀ᶠ η in 𝓝 w, ∀ z ∈ unitSet E, (η, z) ∈ eligible L → P η z :=
  unit_compact.eventually_forall_of_forall_eventually
    (P := fun η z => (η, z) ∈ eligible L → P η z) (in_sphere L P H a ho hb)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness
