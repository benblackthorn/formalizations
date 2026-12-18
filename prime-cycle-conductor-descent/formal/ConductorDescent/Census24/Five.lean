module

public import ConductorDescent.Census24.Coverage
import ConductorDescent.Census24.Conclusion
import ConductorDescent.Boundary.Roots

/-!
# The census at alphabet order five

The upper bound for the normalized set and the exhibited pairs
give equality. Each exhibited pair is reached from one of the
thirty-four inequivalent representatives and has the half-turn.
-/

public section

namespace ConductorDescent.Census24

open Census

theorem five_count : (normalizedPairs 5 (CyclicTime 24)).encard = 405504 :=
  le_antisymm five_bound five_lower

theorem five_classes : (cyclicClasses 5 24).encard = 34 := by
  have hζ := Boundary.root_primitive 5 (by decide)
  have h := classes_of_coverage hζ (by decide : 1 ≤ 1) (base_coverage five_bound hζ).subset
  exact (congrArg Set.encard h).trans (seedClasses_count hζ (by decide : 1 ≤ 1))

theorem five_half {A B : CyclicTime 24 → ℂ}
    (h : (A,B) ∈ normalizedPairs 5 (CyclicTime 24)) (x : CyclicTime 24) :
    A (x * Multiplicative.ofAdd 12) = star (A x) ∧
    B (x * Multiplicative.ofAdd 12) = star (B x) := by
  have hζ := Boundary.root_primitive 5 (by decide)
  obtain ⟨i,hi⟩ := (base_coverage five_bound hζ).subset h
  change evaluate (Boundary.root 5) (catalogue i) = (A,B) at hi
  have hh := (catalogue_half i).conjugates hζ x
  rwa [hi] at hh

end ConductorDescent.Census24
