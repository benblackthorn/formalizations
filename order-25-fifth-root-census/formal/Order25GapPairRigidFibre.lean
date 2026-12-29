module

public import Order25GapPairRigidAttainer

public section

/- Any chosen label is forced by ordinary equivalence. Transpose reverses only
   its orientation bit. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Counts

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Choose the label whose representative is ordinarily equivalent to A. -/
def label (A : Attainer) := Classical.choose (exists_label A)
/-- Forget the orientation of the attaining class. -/
def wide (A : Attainer) := (label A).1

theorem hits (A : Attainer) : Compare A.val (present (label A)).val :=
  Classical.choose_spec (exists_label A)

theorem label_forced {A : Attainer} {l : Label}
    (h : Compare A.val (present l).val) : label A = l :=
  inject_label (l := label A) (m := l) (compare_join (compare_reverse (hits A)) h)

theorem label_present (l : Label) : label (present l) = l :=
  label_forced (compare_self _)

theorem label_rotate (A : Attainer) : label (rotate A) = swap (label A) := by
  apply label_forced
  rw [rotates,swap_value]
  exact compare_flip (hits A)

theorem ordinary_iff (A B : Attainer) : GapData.ordinary A B ↔ label A = label B := by
  constructor
  · intro h
    exact label_forced (compare_join h (hits B))
  · intro e
    have h := hits A
    rw [e] at h
    exact compare_join h (compare_reverse (hits B))

theorem drop_bit (l m : Label) : (l=m ∨ swap l=m) ↔ l.1=m.1 := by
  constructor
  · rintro (e|e)
    · exact congrArg Prod.fst e
    · exact (congrArg (fun t : Label => t.1) e : (swap l).1=m.1)
  · rcases l with ⟨i,b⟩
    rcases m with ⟨j,c⟩
    intro e
    change i=j at e
    subst j
    cases b <;> cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem extended_iff (A B : Attainer) : GapData.extended A B ↔ wide A = wide B := by
  change (GapData.ordinary A B ∨ Compare (transposed A.val) B.val) ↔ (label A).1=(label B).1
  rw [← rotates A]
  change (GapData.ordinary A B ∨ GapData.ordinary (rotate A) B) ↔ (label A).1=(label B).1
  rw [ordinary_iff,ordinary_iff,label_rotate,drop_bit]

theorem wide_present (i : Fin 13) : wide (present (i,false)) = i := by
  unfold wide
  rw [label_present]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Counts
end
