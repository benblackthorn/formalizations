module

public import Order25GapPairRigidThirteen
import Order25GapPairLapAngular
import Order25GapPairOrdinaryFlip
import Order25GapPairOrdinaryAngular

public section

/- Ordinary and transpose-extended relations on the actual attaining physical
   matrices, not merely on a parameter list. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Counts

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

export LegendrePairs.Order25.FifthCensus.GapData (Attainer ordinary extended)

/-- Transpose an attaining table while retaining the defect gap and the spectrum exclusion. -/
def rotate (A : Attainer) : Attainer :=
  ⟨transposed A.val,by
    have ok := (positive_admissible A.val).mpr A.property.1
    obtain ⟨hb,arm,off⟩ := (admissible_iff A.val).mp ok
    refine ⟨(positive_admissible _).mp
      ((admissible_iff _).mpr ⟨transpose_B hb,?_,?_⟩),?_⟩
    · exact arm.elim (fun h => Or.inr h) (fun h => Or.inl h)
    · exact fun e => off ((flip_angular A.val 1).trans e)
    · exact (flip_signed (physical_complete hb)).symm.trans A.property.2⟩

theorem rotates (A : Attainer) : (rotate A).val = transposed A.val := by rfl

/-- The row-side attainer for one of the thirteen normalized nonzero triples. -/
def base (i : Fin 13) : Attainer :=
  ⟨shifted (Rigid.decode i),(positive_domain _).mp (Strips.shifted_domain _),
    (Strips.shifted_result _).2.2.2.2.mpr (Rigid.live i)⟩

/-- An ordinary class label records a normalized triple and the choice of orientation. -/
abbrev Label := Fin 13 × Bool

/-- Take the row-side representative or its transpose as prescribed by the label. -/
def present : Label → Attainer
  | (i,false) => base i
  | (i,true) => rotate (base i)

/-- Toggle the orientation while retaining the normalized triple. -/
@[expose]
def swap (l : Label) : Label := (l.1,!(l.2))

theorem swap_value (l : Label) :
    (present (swap l)).val = transposed (present l).val := by
  rcases l with ⟨i,b⟩
  cases b <;> rfl

theorem exists_label (A : Attainer) : ∃ l, GapData.ordinary A (present l) := by
  have ok := (positive_admissible A.val).mpr A.property.1
  have loc := (physical_maximum.2 A.val ok).mp A.property.2
  obtain ⟨z,n,d⟩ := loc
  obtain ⟨i,eq⟩ := Rigid.represented n
  rcases d with s|s
  · exact ⟨(i,false),compare_join s eq⟩
  · exact ⟨(i,true),compare_flip (compare_join s eq)⟩

theorem inject_label {l m : Label}
    (h : GapData.ordinary (present l) (present m)) : l=m := by
  rcases l with ⟨i,b⟩
  rcases m with ⟨j,c⟩
  cases b <;> cases c
  · have e := Rigid.index_eq (i := i) (j := j) h
    rw [e]
  · exact (Rigid.no_cross (Rigid.decode j) (Rigid.decode i) (compare_reverse h)).elim
  · exact (Rigid.no_cross (Rigid.decode i) (Rigid.decode j) h).elim
  · have e := Rigid.index_eq (i := i) (j := j) (compare_flip h)
    rw [e]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Counts
end
