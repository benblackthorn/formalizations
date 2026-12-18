module

public import ConductorDescent.Interval.FifteenColours
public import ConductorDescent.Interval.TernaryLists

/-!
# Projecting normalized fifteenth-root pairs on C₈

The coincidence totals suffice for the ternary list test. No assumption
on the shape of a lift is required.
-/

public section

namespace ConductorDescent.Interval.Fifteen

open Ternary

variable {ξ : ℂ}

/-- The projected pair belongs to one of the two ternary classes. -/
theorem project_classes (h : IsPrimitiveRoot ξ 15) {P : CyclicPair 8}
    (hp : P ∈ normalizedPairs 15 (CyclicTime 8)) :
    projectAtEight 15 P ∈ small (ξ ^ 5) ∨ projectAtEight 15 P ∈ large (ξ ^ 5) := by
  rcases P with ⟨A, B⟩
  obtain ⟨W, U, rfl⟩ := decode_row h hp.1.1
  obtain ⟨V, Z, rfl⟩ := decode_row h hp.1.2.1
  have sum : key W + key V = 444 := by
    have a := coincidences h hp 1 (by decide)
    have b := coincidences h hp 2 (by decide)
    have c := coincidences h hp 3 (by decide)
    unfold key
    omega
  change (primaryProjection 15 3 ∘ decode ξ W U, primaryProjection 15 3 ∘ decode ξ V Z) ∈ _ ∨
    (primaryProjection 15 3 ∘ decode ξ W U, primaryProjection 15 3 ∘ decode ξ V Z) ∈ _
  rw [decode_project h, decode_project h]
  exact covers_words _ (ternary_counts h hp.2.1 0) (ternary_counts h hp.2.1 1)
    (ternary_counts h hp.2.2 0) (ternary_counts h hp.2.2 1) sum

end ConductorDescent.Interval.Fifteen
