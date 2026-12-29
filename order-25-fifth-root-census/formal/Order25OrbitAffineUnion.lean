module

public import Order25OrbitAffinePhysical
public import Order25OrbitAffineCharacter
import Order25OrbitAffineGram

public section

/- The original table quotient Ordinary, not the quotient enlarged by T.
   No representatives, affine charts, cardinal or rank data are inputs
   to the two physical admission predicates. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
open TransposeJoin

variable {K : Type*} [CommRing K] (w : Fifth K)

/-- The class contains a character-orthogonal table with both projective translations nontrivial. -/
@[expose]
def Intersection (q : OriginalClasses) : Prop :=
  ∃ A : Table, tag A=q ∧ BH w A ∧ HasTranslation A ∧ HasColumn A

/-- The class contains a transpose-stable example with a row or a column translation. -/
@[expose]
def FixedInUnion (q : OriginalClasses) : Prop :=
  ∃ A : Table, tag A=q ∧ BH w A ∧ (HasTranslation A ∨ HasColumn A) ∧ Ordinary (T A) A

/-- Ordinary exponent classes with translations on both sides and both orthogonality conditions. -/
abbrev BothClasses := {q : OriginalClasses // Intersection w q}
/-- The transpose-stable classes in the union of the two translation families. -/
abbrev UnionFixed := {q : OriginalClasses // FixedInUnion w q}

variable [IsDomain K] [CharZero K]

theorem intersection_iff (q : OriginalClasses) : Intersection w q ↔ Covered q := by
  constructor
  · rintro ⟨A,rfl,h⟩
    exact (covered_iff w A).mpr h
  · rintro ⟨b,e⟩
    exact ⟨array b,e,(covered_iff w (array b)).mp ⟨b,rfl⟩⟩

theorem union_iff (q : OriginalClasses) :
    FixedInUnion w q ↔ Covered q ∧ FixedByT q := by
  constructor
  · rintro ⟨A,rfl,p,one,t⟩
    have fixed := (fixed_at A).mpr t
    have arms := fixed_arms A (full_sep (full_of_bh w p).1) fixed one
    exact ⟨(covered_iff w A).mpr ⟨p,arms⟩,fixed⟩
  · rintro ⟨h,fixed⟩
    obtain ⟨A,e,p,r,_⟩ := (intersection_iff w q).mpr h
    exact ⟨A,e,p,Or.inl r,(fixed_at A).mp (by rw [e]; exact fixed)⟩

/-- Both directions preserve the same original ordinary class. -/
def bothEquivalence : BothClasses w ≃ Physical where
  toFun q := ⟨q.val,(intersection_iff w _).mp q.property⟩
  invFun q := ⟨q.val,(intersection_iff w _).mpr q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Identify the fixed classes in the union with those represented by the coefficient grids. -/
def fixedEquivalence : UnionFixed w ≃ PhysicalFixed where
  toFun q := ⟨q.val,(union_iff w _).mp q.property⟩
  invFun q := ⟨q.val,(union_iff w _).mpr q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Affine grid orbits index the classes with both translation kernels nontrivial. -/
noncomputable def bothChart : BothClasses w ≃ Classes :=
  (bothEquivalence w).trans chartClasses.symm

/-- Enumerate transpose-stable classes in the union via the represented fixed classes. -/
@[instance_reducible] noncomputable def unionTable : Fintype (UnionFixed w) := by
  letI : Fintype PhysicalFixed := physicalTable
  exact Fintype.ofEquiv PhysicalFixed (fixedEquivalence w).symm

theorem fixed_union_count :
    @Fintype.card (UnionFixed w) (unionTable w) = 820 := by
  let : Fintype PhysicalFixed := physicalTable
  let : Fintype (UnionFixed w) := unionTable w
  exact (Fintype.card_congr (fixedEquivalence w)).trans physical_count

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
