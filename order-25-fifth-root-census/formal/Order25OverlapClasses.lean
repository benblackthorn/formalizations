module

public import Order25RowIncidence
public import Order25LinesClasses
import Order25LinesRecognition
import Order25OverlapPhysical
import Order25OverlapActor

/-! Separate ordinary classes with translations on both axes from those with only a row
translation. -/

public section

namespace Order25.RowIncidence.Physical
open LegendrePairs.Order25.Lines (Chart Decodes RowArm row_arm_iff chart_decodes)
open LegendrePairs.Order25.Lines.Orbit
  (point act_point Deck Classes tag realizeChart q q_read same)

theorem route {B C : Chart} (h : q (point B) = q (point C)) :
    Common B.π ↔ Common C.π := by
  obtain ⟨g,e⟩ := (same _ _).mp h
  rw [act_point] at e
  exact (moving g B).symm.trans (gauge e)

/-- This is a subset of the ordinary row-arm classes. No transpose
identification is made in the class relation itself. -/
@[expose]
def Both (c : Classes) : Prop :=
  ∃ H : Deck, tag H = c ∧ RowArm (fun i j => H.val j i)

theorem both_point (B : Chart) : Both (q (point B)) ↔ Common B.π := by
  constructor
  · rintro ⟨H,e,ha⟩
    obtain ⟨C,d⟩ := (row_arm_iff H.val).mp H.property
    have h : q (point C) = q (point B) := (q_read (H := H) d).trans e
    exact (route h).mp ((overlap d).mp ha)
  · intro h
    have d : Decodes (realizeChart B).val B := chart_decodes B
    exact ⟨realizeChart B,(q_read (H := realizeChart B) d).symm,(overlap d).mpr h⟩

theorem both_tag (H : Deck) : Both (tag H) ↔ RowArm (fun i j => H.val j i) := by
  obtain ⟨B,d⟩ := (row_arm_iff H.val).mp H.property
  have h := both_point B
  rw [q_read (H := H) d] at h
  exact h.trans (overlap d).symm

theorem row_only {H : Deck} {B : Chart} (d : Decodes H.val B) :
    ¬ Both (tag H) ↔ ¬ Common B.π :=
  not_congr ((both_tag H).trans (overlap d))

end Order25.RowIncidence.Physical
