module

public import ConductorDescent.Applications.CensusSets
public import ConductorDescent.Applications.PentagonTurn
import ConductorDescent.Boundary.Roots

/-!
# Coverage at alphabet order five

The exhibited pairs give the lower bound. Under the matching
upper bound they account for every projected exponent pair,
including its allowed changes of coordinates.
-/

public section

namespace ConductorDescent.Census24

open Census Pentagon

theorem five_lower : 405504 ≤ (normalizedPairs 5 (CyclicTime 24)).encard := by
  have hζ := Boundary.root_primitive 5 (by decide)
  rw [← exhibited_count hζ]
  exact Set.encard_le_encard (exhibited_subset hζ (by decide : 1 ≤ 1))

theorem base_coverage (h : BaseBound) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    normalizedPairs 5 (CyclicTime 24) = exhibited ζ := by
  have hf : (exhibited ζ).Finite := Set.finite_range _
  exact (hf.eq_of_subset_of_encard_le (exhibited_subset hζ (by decide : 1 ≤ 1))
    (h.trans (exhibited_count hζ).symm.le)).symm

theorem reached (h : BaseBound) {p : Census.Words} (hv : Valid p) :
    ∃ i : Fin 34, Reaches (seed i) p := by
  have hζ := Boundary.root_primitive 5 (by decide)
  obtain ⟨i,hi⟩ := (base_coverage h hζ).subset (hv.normalized hζ)
  rw [← evaluate_injective hζ hi]
  exact ⟨_,catalogue_reached i⟩

end ConductorDescent.Census24
