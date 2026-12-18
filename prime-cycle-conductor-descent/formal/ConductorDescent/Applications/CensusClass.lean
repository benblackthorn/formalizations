module

public import ConductorDescent.Applications.CensusInvariant

/-!
# Equality of classes and paths

The classes in the statement are images of equivalence classes
under the injective inclusion of normalized pairs.
-/

public section

namespace ConductorDescent.Census

variable {a : ℕ} {P Q : Normal a}

theorem classes_eq (h : Relation.EqvGen Move P Q) :
    cyclicClass (5 ^ a) P = cyclicClass (5 ^ a) Q := by
  ext x
  constructor
  · rintro ⟨R, hr, rfl⟩
    exact ⟨R, Relation.EqvGen.trans _ _ _ (.symm _ _ h) hr, rfl⟩
  rintro ⟨R, hr, rfl⟩
  exact ⟨R, Relation.EqvGen.trans _ _ _ h hr, rfl⟩

theorem path_of_equal_classes
    (h : cyclicClass (5 ^ a) P = cyclicClass (5 ^ a) Q) :
    Relation.EqvGen Move P Q := by
  have hq : Q.val ∈ cyclicClass (5 ^ a) Q := ⟨Q, Relation.EqvGen.refl _, rfl⟩
  rw [← h] at hq
  obtain ⟨R, hr, he⟩ := hq
  obtain rfl : R = Q := Subtype.ext he
  exact hr

end ConductorDescent.Census
