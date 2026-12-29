module

public import RFT31CyclicPooled

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre

open BoundaryFibre

variable {ξ ω t : ℂ} {x y : Time → ℂ}

theorem same_period (hω : IsPrimitiveRoot ω 26)
    (h : ∀ k, profile (forward ω) (backward ω) x k =
      profile (forward ω) (backward ω) y k) : period x = period y := by
  apply forward_injective hω
  funext k
  rw [← profile_transform hω, ← profile_transform hω]
  exact h k

/-- An arbitrary mate is a unit point of the opposite individual fibre,
and every such point is a mate. -/
theorem mate_iff {w : Time → ℂ} (hω : IsPrimitiveRoot ω 26)
    (h : y ∈ mates x) (hw : ∀ k, profile (forward ω) (backward ω) y k = w k)
    (z : Time → ℂ) : z ∈ mates x ↔ unitRow z ∧ z ∈ actual ω w := by
  constructor
  · intro hz
    refine ⟨hz.2.2.1, hz.1, unit_ne hz.2.2.1, ?_⟩
    intro k
    rw [← hw k]
    exact add_left_cancel ((pooled_profile hω hz.2 k).trans
      (pooled_profile hω h.2 k).symm)
  · rintro ⟨hu, hz⟩
    have he : period z = period y := same_period hω fun k =>
      (hz.2.2 k).trans (hw k).symm
    refine ⟨hz.1, h.2.1, hu, ?_⟩
    intro j hj
    rw [he]
    exact h.2.2.2 j hj

theorem finite_mates {w : Time → ℂ} (hf : full ω w)
    (he : ∀ z, z ∈ mates x ↔ unitRow z ∧ z ∈ actual ω w) :
    (mates x).Finite ∧ (torsionMates x).Finite := by
  have hm : (mates x).Finite := hf.2.subset fun z hz => ((he z).mp hz).2
  exact ⟨hm, hm.subset fun _ h => h.1⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre
