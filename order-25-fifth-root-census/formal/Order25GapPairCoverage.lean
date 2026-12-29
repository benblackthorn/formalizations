module

public import Order25GapPairOrdinaryChart

public section

/- Reduce the upper bound and equality classification to exclusion outside the two placements.
-/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The actual fifth-root matrix belongs to the census and lacks the primary Fourier polynomial. -/
def admissible (A : EMatrix) : Prop := domain phase physicalB physicalR physicalC A
/-- The real-minus-rational defects on the census outside the Fourier spectrum. -/
def values : Set ℤ := {g | ∃ A : EMatrix, admissible A ∧ signed phase A = g}

/-- Every admissible matrix outside profile 00001 in both orientations has gap below 48. -/
def Outside : Prop :=
  ∀ A : EMatrix, admissible A → ¬Charted A → signed phase A < 48

/-- The maximum gap is 48, with equality exactly on the centered nonzero family up to transpose. -/
def upperAndLocation : Prop :=
  IsGreatest values 48 ∧
    ∀ A : EMatrix, admissible A → (signed phase A = 48 ↔ locus A)

theorem positive_admissible (A : EMatrix) : admissible A ↔ GapData.domain A :=
  positive_domain A

theorem positive_values : values = GapData.values := by
  apply Set.ext
  intro g
  constructor
  · rintro ⟨A,h,r⟩
    exact ⟨A,(positive_admissible A).mp h,r⟩
  · rintro ⟨A,h,r⟩
    exact ⟨A,(positive_admissible A).mpr h,r⟩

theorem locus_placed {A : EMatrix} (h : locus A) : Charted A := by
  obtain ⟨z,_,e⟩ := h
  exact ⟨Strips.place (Strips.small z),e⟩

theorem top_placed (outside : Outside) (A : EMatrix)
    (inScope : admissible A) (high : 48 ≤ signed phase A) : Charted A := by
  by_contra h
  exact (not_lt_of_ge high) (outside A inScope h)

theorem coverage : Outside ↔ upperAndLocation := by
  constructor
  · intro dead
    constructor
    · refine ⟨⟨witness,actual_domains.1,witness_at_top⟩,?_⟩
      rintro g ⟨A,h,rfl⟩
      by_cases p : Charted A
      · exact (charted_result p).1
      · exact (dead A h p).le
    · intro A h
      exact ⟨fun e => (charted_result (top_placed dead A h e.ge)).2.mp e,
        fun l => (locus_attains l).1⟩
  · rintro ⟨top,locate⟩ A h out
    have le : signed phase A ≤ 48 := top.2 ⟨A,h,rfl⟩
    exact lt_of_le_of_ne le (fun e => out (locus_placed ((locate A h).mp e)))

theorem admissible_iff (A : EMatrix) :
    admissible A ↔ physicalB A ∧ (physicalR A ∨ physicalR (transposed A)) ∧
      (angular phase A 1).charpoly ≠ fourier := by
  unfold admissible
  rw [positive_domain,positive_angle]; rfl

theorem outside_intro
    (h : ∀ A : EMatrix, admissible A → 48 ≤ signed phase A → Charted A) : Outside := by
  intro A ha out
  exact lt_of_not_ge (fun high => out (h A ha high))

theorem outside_bounds (h : Outside) :
    IsGreatest values 48 ∧
      ∀ A : EMatrix, admissible A → (signed phase A = 48 ↔ locus A) :=
  coverage.mp h

theorem exact_slots :
    admissible witness ∧ admissible mate ∧
    signed phase witness = 48 ∧ defect ℝ phase witness = 64 ∧ defect ℝ phase mate = 64 ∧
    defect ℚ phase witness = 16 ∧ defect ℚ phase mate = 40 ∧
    ∀ w : Fˣ, (angular phase witness w).charpoly = (angular phase mate w).charpoly :=
  fixed_slots

end LegendrePairs.Order25.FifthCensus.GapPair.Projected
end
