module

public import Order25LinesPositiveArm
public import Order25LinesClasses
import Order25LinesRecognition

/-! Embed ordinary row-translation matrix classes into ordinary exponent-table classes and
recover the column translation test. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Compare

open LegendrePairs.QuinticTranslation.LabelGuard (Table)
open LegendrePairs.QuinticTranslation.LabelGuard.TransposeJoin (T)
open LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer (HasTranslation)
open LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized (HasColumn)
open LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
open scoped Classical ComplexConjugate

theorem unique_digits (A B : Table) (h : table A = table B) : A=B := by
  funext i j
  exact tone_inj (congrFun (congrFun h i) j)

/-- Choose fifth-root exponents for the entries of a labelled matrix. -/
noncomputable def digits (H : Deck) : Table := Classical.choose (actual_entries H.property.1)

theorem read_back (H : Deck) : table (digits H) = H.val :=
  (Classical.choose_spec (actual_entries H.property.1)).1.symm

theorem positive_digits (H : Deck) : Affine.Positive.Butson (digits H) := by
  have hb : Butson (table (digits H)) := by rw [read_back]; exact H.property.1
  have ht : Gram (table (T (digits H))) := by
    rw [same_transpose,read_back]
    obtain ⟨B,k⟩ := reading H
    exact k.physical.2.1
  exact ⟨hb.1,hb.2,ht⟩

theorem row_digits (H : Deck) : HasTranslation (digits H) := by
  apply (arm_table (digits H) (positive_digits H).2.1).mp
  rw [read_back]
  exact H.property.2

theorem col_digits (H : Deck) :
    HasColumn (digits H) ↔ RowArm (fun i j => H.val j i) := by
  rw [same_column,← arm_table (T (digits H)) (positive_digits H).2.2,
    same_transpose,read_back]

theorem raw_tag_eq (H G : Deck) :
    Affine.tag (digits H) = Affine.tag (digits G) ↔ PhysicalOrd H.val G.val := by
  rw [← ordinary_table,read_back,read_back]

/-- Embed the ordinary matrix classes into the quotient of exponent arrays before counting the
fixed classes. -/
@[expose]
noncomputable def restore : Classes → Affine.OriginalClasses :=
  Quotient.lift (fun H : Deck => Affine.tag (digits H))
    (fun H G h => (raw_tag_eq H G).mpr ((tag_eq H G).mp (Quotient.sound h)))

theorem restore_tag (H : Deck) : restore (tag H) = Affine.tag (digits H) := rfl

theorem restore_read (H : Deck) (A : Table) (h : table A = H.val) :
    restore (tag H) = Affine.tag A := by
  rw [restore_tag,unique_digits _ _ ((read_back H).trans h.symm)]

theorem restore_injective : Function.Injective restore := by
  intro x y
  refine Quotient.inductionOn x ?_
  intro H
  refine Quotient.inductionOn y ?_
  intro G
  exact fun he => (tag_eq H G).mpr ((raw_tag_eq H G).mp he)

/-- Evaluate the exponents to obtain a Butson matrix with a row translation. -/
noncomputable def asDeck (A : Table) (h : Affine.Positive.Butson A)
    (t : HasTranslation A) : Deck :=
  ⟨table A,⟨h.1,h.2.1⟩,(arm_table A h.2.1).mpr t⟩

theorem asDeck_tag (A : Table) (h : Affine.Positive.Butson A)
    (t : HasTranslation A) : restore (tag (asDeck A h t)) = Affine.tag A :=
  restore_read _ A rfl

theorem asDeck_col (A : Table) (h : Affine.Positive.Butson A)
    (t : HasTranslation A) (u : HasColumn A) :
    RowArm (fun i j => (asDeck A h t).val j i) :=
  (arm_table (T A) h.2.2).mpr ((same_column _).mp u)

end LegendrePairs.Order25.Lines.Orbit.Compare
