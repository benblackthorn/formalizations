module

public import ConductorDescent.Applications.BandObstruction
public import ConductorDescent.Applications.CoverTen

/-!
# The restricted ten-level test for stabilization

The two end comparisons and the total number of occupied levels
refer only to the uncoloured height words. They can be imposed
alongside the spectral obstruction before looking for anchors.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

variable {K : Type*} [Field K] [CharP K 5] [IsAlgClosed K] {ω : K}

theorem failure_iff_ten (hω : IsPrimitiveRoot ω 29) :
    ¬StableFrom 2 ↔
      ∃ n < 327, ∃ U V, MinimalMotion.Candidate n U V ∧
        (levels U).card + (levels V).card ≤ 10 ∧
        (∃ a b w, 3 ≤ w ∧ w ≤ 24 ∧ Band U a w ∧ Band V b w ∧
          (∃ i, a < U i ∧ U i < a + w) ∧ (∃ i, b < V i ∧ V i < b + w) ∧
          Ends U V a b w ∧ Ends V U b a w ∧ Test ω U V a b w) ∧
        ∃ A B, Frame A B U V 5 := by
  rw [failure_iff_bands hω]
  constructor
  · rintro ⟨n, hn, U, V, h, ⟨a, b, w, hl, hh, hu, hv, he⟩, A, B, hf⟩
    obtain ⟨hi, hj, hx, hy⟩ := candidate_ends h hf hu hv
    exact ⟨n, hn, U, V, h, ten h hf,
      ⟨a, b, w, hl, hh, hu, hv, hi, hj, hx, hy, he⟩, A, B, hf⟩
  rintro ⟨n, hn, U, V, h, _, ⟨a, b, w, hl, hh, hu, hv, _, _, _, _, he⟩, hf⟩
  exact ⟨n, hn, U, V, h, ⟨a, b, w, hl, hh, hu, hv, he⟩, hf⟩

end ConductorDescent.HeightFactors
