module

public import Order25LinesTurn
import Order25UnionTransport

/-! Recover a row-side representative for a transpose-fixed class with a column translation. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Compare

open LegendrePairs.QuinticTranslation.LabelGuard (Table)
open LegendrePairs.QuinticTranslation.LabelGuard.TransposeJoin (T)
open LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
open scoped Classical ComplexConjugate

open Order25.RowIncidence.Physical (Both arm_iff)

/-- Some representative of the class is ordinarily equivalent to its transpose. -/
@[expose]
def FixedBoth (c : Classes) : Prop :=
  ∃ H : Deck, tag H = c ∧ PhysicalOrd (fun i j => H.val j i) H.val

theorem fixed_implies_both (c : Classes) (h : FixedBoth c) : Both c := by
  obtain ⟨H,t,a⟩ := h
  exact ⟨H,t,(arm_iff a).mpr H.property.2⟩

theorem fixed_rep (H : Deck) :
    PhysicalOrd (rot H.val) H.val ↔ Affine.FixedByT (restore (tag H)) := by
  rw [restore_tag,Affine.fixed_at,← Affine.tag_eq,← ordinary_table,
    same_transpose,read_back]; rfl

theorem fixed_at_class (c : Classes) :
    FixedBoth c ↔ Affine.FixedByT (restore c) := by
  constructor
  · rintro ⟨H,rfl,h⟩
    exact (fixed_rep H).mp h
  · refine Quotient.inductionOn c ?_
    intro H h
    exact ⟨H,rfl,(fixed_rep H).mpr h⟩

theorem fixed_iff (x : TwoArm) : turn x = x ↔ FixedBoth x.val := by
  rw [original_fixed_iff,two_read,fixed_at_class]

theorem eligible (c : Classes) :
    FixedBoth c ↔ Affine.Positive.Eligible (restore c) := by
  constructor
  · rintro ⟨H,rfl,h⟩
    have t := (fixed_rep H).mp h
    rw [restore_tag,Affine.fixed_at] at t
    exact ⟨digits H,rfl,positive_digits H,Or.inl (row_digits H),t⟩
  · rintro ⟨A,t,_,_,h⟩
    exact (fixed_at_class c).mpr ⟨A,t,h⟩

theorem positive_transpose (A : Table) (h : Affine.Positive.Butson A) :
    Affine.Positive.Butson (T A) :=
  ⟨fun i j => h.1 j i,h.2.2,h.2.1⟩

/-- Recover a fixed class on the column side through transposition. Ordinary equivalence
identifies the resulting row representative with the given class. -/
theorem eligible_preimage (q : Affine.OriginalClasses) (h : Affine.Positive.Eligible q) :
    ∃ c : Classes, restore c = q := by
  obtain ⟨A,e,hb,ha,ho⟩ := h
  rcases ha with t|u
  · exact ⟨tag (asDeck A hb t),(asDeck_tag A hb t).trans e⟩
  · have ht := positive_transpose A hb
    have tr := (same_column A).mp u
    exact ⟨tag (asDeck (T A) ht tr),(asDeck_tag _ ht tr).trans
      (((Affine.tag_eq _ _).mpr ho).trans e)⟩

end LegendrePairs.Order25.Lines.Orbit.Compare
