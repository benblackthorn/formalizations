module

public import ConductorDescent.Applications.QuarterChange
import ConductorDescent.Applications.ArcMirror

/-!
# One orientation bit for a matched pair

Translation by two interchanges both child pairs on a row.
Simultaneous time reversal interchanges the odd children on
both rows. These moves commute with folding from eight columns.
Together they leave only the relative choice of odd children.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Parity Pentagon.Positive

/-- A match at four columns with a match above it at eight. -/
@[expose]
def Extends (F G : Frame 5 4) : Prop :=
  Matches False F G ∧ ∃ A B : Frame 5 8, Matches False A B ∧
    parent (m := 4) A = F ∧ parent (m := 4) B = G

variable {F G : Frame 5 4} {u v r s : Bool}

private def shiftBy (u : Bool) := if u then 2 else 0

private theorem step (u : Bool) : Step (shiftBy u) := by
  unfold Step shiftBy
  cases u <;> decide

private theorem adjust (u v : Bool) (F : Frame 5 4) :
    roll (shiftBy u) (change u v F) = change false (u ^^ v) F := by
  funext j
  rcases four j with rfl | rfl | rfl | rfl <;> cases u <;> cases v <;> rfl

private theorem roll_both (h : Extends (change u v F) (change r s G)) :
    Extends (change false (u ^^ v) F) (change false (r ^^ s) G) := by
  obtain ⟨hm,A,B,hg,ha,hb⟩ := h
  rw [← adjust, ← adjust]
  refine ⟨hm.roll _ _,_,_,hg.roll (shiftBy u) (shiftBy r),?_,?_⟩
  · rw [parent_roll (by decide) (step u), ha]
  rw [parent_roll (by decide) (step r), hb]

private def flip {m : ℕ} (F : Frame 5 m) := mirror (spin 10 F)

private theorem flip_match {m : ℕ} [NeZero m] {A B : Frame 5 m} (h : Matches False A B) :
    Matches False (flip A) (flip B) := by
  refine ⟨⟨size_mirror (size_spin _ h.left.size),False.elim⟩,
    ⟨size_mirror (size_spin _ h.right.size),False.elim⟩,?_⟩
  simpa only [flip, Linked, charge_mirror] using link_spin 10 h.linked

private theorem flip_change (F : Frame 5 4) (t : Bool) :
    flip (change false t F) = change false (!t) F := by
  funext j d
  rw [flip, mirror, spin, show (2 : Digit 5)^10 = -1 by decide, neg_one_mul, neg_neg]
  rcases four j with rfl | rfl | rfl | rfl <;> cases t <;> rfl

private theorem flip_both (h : Extends F G) : Extends (flip F) (flip G) := by
  obtain ⟨hm,A,B,hg,ha,hb⟩ := h
  refine ⟨flip_match hm,_,_,flip_match hg,?_,?_⟩
  · rw [flip, mirror_parent (by decide), spin_parent, ha]; rfl
  rw [flip, mirror_parent (by decide), spin_parent, hb]; rfl

private theorem unchanged (F : Frame 5 4) : change false false F = F := by
  funext j
  rcases four j with rfl | rfl | rfl | rfl <;> rfl

theorem relative (h : Extends (change u v F) (change r s G)) :
    ∃ t : Bool, Extends F (change false t G) := by
  have he := roll_both h
  cases hu : u ^^ v with
  | false =>
    rw [hu, unchanged] at he
    exact ⟨r ^^ s,he⟩
  | true =>
    rw [hu] at he
    have hh := flip_both he
    rw [flip_change, flip_change, show (!true) = false from rfl, unchanged] at hh
    exact ⟨_,hh⟩

end ConductorDescent.Pentagon.Quarter
