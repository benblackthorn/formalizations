module

public import Order25NegLines
public import Order25LinesCycles
import Order25CrossLines
import Order25LinesCycleSizes
import Order25LinesCycleFactors

/-! Parametrize stable direction profiles for reflection. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Tame

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open Order25.RowIncidence.Geometry (Line Labels)
open Order25.RowIncidence.Geometry.Reversal (negRow invariant_iff choice bit
  odd_choice bit_choice determine)

/-- Precompose the row permutation by negation and normalize its output again. -/
noncomputable abbrev flipLine := _root_.Order25.RowIncidence.Geometry.Reversal.image

theorem flip_back (l : Line) : flipLine (flipLine l) = l := by
  change _root_.Order25.RowIncidence.Geometry.Cross.image negRow
    (_root_.Order25.RowIncidence.Geometry.normal (negRow.trans l.val)) = l
  have e : negRow.trans (negRow.trans l.val) = l.val := by
    apply Equiv.ext
    intro s
    exact congrArg l.val (neg_neg s)
  rw [_root_.Order25.RowIncidence.Geometry.Cross.image_normal,e,
    _root_.Order25.RowIncidence.Geometry.normal_line]

/-- A single binary choice indexes the two directions fixed by reflection. -/
noncomputable def fixedFlip : FixedBy flipLine ≃ Bool where
  toFun t := bit t.val
  invFun b := ⟨choice b,(invariant_iff _).mpr (odd_choice b)⟩
  left_inv t := Subtype.ext (determine _ ((invariant_iff _).mp t.property))
  right_inv b := bit_choice b

theorem fixedFlip_card : Nat.card (FixedBy flipLine) = 2 := by
  rw [Nat.card_congr fixedFlip,Nat.card_eq_fintype_card]; decide

theorem line_size : Nat.card Line = 6 :=
  Nat.card_eq_fintype_card.trans _root_.Order25.RowIncidence.Geometry.sizes.2.2

/-- Profiles preserved by row negation and the fibre scaling by q. -/
abbrev Mirrors (q : Nonzero5) := {L : Labels // Stable (spinMirror q).actor L}

theorem mirror_read (q : Nonzero5) (L : Labels) :
    Stable (spinMirror q).actor L ↔ ∀ k, flipLine (L (q.val*k)) = L k := by
  rw [spinMirror_key]
  have e : mirror=negRow := Equiv.ext fun _ => rfl
  rw [e]; rfl

/-- Read a stable profile as a section with reflection at each fibre step. -/
def mirrorStride (q : Nonzero5) : Mirrors q ≃ Stride q.val (fun _ => flipLine) where
  toFun x := ⟨x.val,(mirror_read _ _).mp x.property⟩
  invFun x := ⟨x.val,(mirror_read _ _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mirror_labels (q : Nonzero5) (h : q.val ≠ 1) :
    Nat.card (Mirrors q) = if q.val = -1 then 72 else 12 := by
  rw [Nat.card_congr (mirrorStride q)]
  by_cases hn : q.val = -1
  · have pair (k : F) : Nat.card (PairAt (fun _ => flipLine) k) = 6 :=
      (full_card (fun l => flipLine (flipLine l)) flip_back).trans line_size
    rw [ite_eq_left hn,hn,paired_size,fixedFlip_card,pair 1]
  · have lap (l : Line) : flipLine (flipLine (flipLine (flipLine l))) = l := by
      rw [flip_back,flip_back]
    have p : q.val = 2 ∨ q.val = 3 := (spinMirror q).primitive h hn
    rw [ite_eq_right hn,quartet_size _ p (fun _ => flipLine) lap,fixedFlip_card,line_size]

end LegendrePairs.Order25.Lines.Orbit.Tame
