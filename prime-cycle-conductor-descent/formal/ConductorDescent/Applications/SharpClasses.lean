module

public import ConductorDescent.Applications.ThreeClasses
public import ConductorDescent.Statements.CyclicPairs

/-!
# The remaining order-125 case at length 24

If the alphabet descends at order 25, any counterexample uses
four classes of nonidentity labels up to inversion, with exactly
ten sites in each class. A primitive label exists and the signed
residues admit no simultaneous centered lift.
-/

public section

namespace ConductorDescent

/-- Exact occupancy and absence of an integer lift at length 24. -/
@[expose]
def SharpPair (A B : CyclicTime 24 → ℂ) : Prop :=
  let U := labels A ∪ labels B
  let T := U.image orientedLabel
  (T.erase 1).card = 4 ∧
    (∀ z ∈ T, occurrences (fun i => orientedLabel (augmented A B i ^ 5)) z = 10) ∧
    ∃ ζ ∈ U, IsPrimitiveRoot ζ 25 ∧ ¬ Dilation.Lifts 25 (Dilation.classes 25 ζ U)

theorem sharp_of_impure {A B : CyclicTime 24 → ℂ}
    (hs : normalizedPairs 25 (CyclicTime 24) ⊆ normalizedPairs 5 (CyclicTime 24))
    (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 24))
    (hn : (A, B) ∉ normalizedPairs 5 (CyclicTime 24)) : SharpPair A B := by
  have hm := split_of_normalized (r := 5) (n := 2) (by simp [CyclicTime]) hp
  have ht := hm.label_estimate (by decide)
  have hc : (((labels A ∪ labels B).image orientedLabel).erase 1).card = 4 := by
    have hl := ht.1
    by_contra he
    exact hn (three_classes_suffice hs hm hp (by omega))
  exact ⟨hc, ht.2 hc (by decide), no_lift_at_twenty_five hs hm hp hn⟩

end ConductorDescent
