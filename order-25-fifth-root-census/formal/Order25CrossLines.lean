module

public import Order25QuarterLines
import Order25ShiftSlice

/-! Count stable assignments of directions under a shift combined with a reflection or quarter
turn. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Cross
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open scoped Classical

/-- Precompose the direction permutation by r and normalize its values at zero and one. -/
@[expose]
def image (r : Equiv.Perm F) (l : Line) : Line := normal (r.trans l.val)
/-- The fourth iterate of the row permutation is the identity. -/
@[expose]
def Period (r : Equiv.Perm F) : Prop := ∀ s : F, r (r (r (r s))) = s
/-- The fixed normalized directions are exactly the two permutations fixing 0 and 1 that
satisfy ℓ(−s) = −ℓ(s). -/
def Two (r : Equiv.Perm F) : Prop := ∀ l : Line, image r l = l ↔ Reversal.oddRay l

variable (r : Equiv.Perm F)

theorem image_normal (p : Equiv.Perm F) :
    image r (normal p) = normal (r.trans p) := by
  obtain ⟨a,h,_⟩ := (line_iff (normal p).val p).mp (normal_line (normal p))
  have eq : r.trans (normal p).val = act a (r.trans p) := by
    rw [← h]; rfl
  rw [image,eq,normal_act]

theorem period_image (hr : Period r) (l : Line) :
    image r (image r (image r (image r l))) = l := by
  change image r (image r (image r (normal (r.trans l.val)))) = l
  rw [image_normal,image_normal,image_normal]
  have e : r.trans (r.trans (r.trans (r.trans l.val))) = l.val := by
    apply Equiv.ext
    intro s
    change l.val (r (r (r (r s)))) = l.val s
    rw [hr s]
  rw [e,normal_line]

/-- Assignments invariant under shifting the fibres by e and acting on their directions by r. -/
abbrev Stable (e : F) := {L : Labels // ∀ k, image r (L (k+e)) = L k}

theorem lap (e : F) (k : F) : ((((k+e)+e)+e)+e)+e = k :=
  (by decide : ∀ a x : F, ((((x+a)+a)+a)+a)+a=x) e k

variable (e : F)

theorem image_alone (hr : Period r) (L : Stable r e) (k : F) :
    image r (L.val k) = L.val k := by
  let p := image r
  let a := L.val
  have h (j : F) : p (a (j+e)) = a j := L.property j
  calc
    _ = p (p (p (p (p (a (((((k+e)+e)+e)+e)+e)))))) := by
      unfold p
      rw [lap,period_image r hr]
    _ = _ := by rw [h,h,h,h,h]

theorem sole (hr : Period r) (he : e ≠ 0) (L : Stable r e) (k : F) :
    L.val k = L.val 0 := by
  have hx (j : F) : L.val (j+e) = L.val j :=
    (image_alone r e hr L (j+e)).symm.trans (L.property j)
  exact Shift.sole he ⟨L.val,hx⟩ k

/-- For nonzero e the stable assignments are constant, one per odd direction. -/
def layout (hr : Period r) (two : Two r) (he : e ≠ 0) : Bool ≃ Stable r e where
  toFun b := ⟨fun _ => Reversal.choice b,fun _ => (two _).mpr (Reversal.odd_choice b)⟩
  invFun L := Reversal.bit (L.val 0)
  left_inv b := Reversal.bit_choice b
  right_inv L := Subtype.ext (funext fun k =>
    (Reversal.determine _ ((two _).mp (image_alone r e hr L 0))).trans
      (sole r e hr he L k).symm)

theorem number (hr : Period r) (two : Two r) (he : e ≠ 0) :
    Fintype.card (Stable r e) = 2 :=
  (Fintype.card_congr (layout r e hr two he)).symm.trans (by decide)

theorem negPeriod : Period Reversal.negRow := by
  intro s
  change -(-(-(-s))) = s
  simp only [neg_neg]

theorem quarterPeriod (m : Quarter.Mult) : Period (Quarter.perm m) := by
  intro s
  change m.val*(m.val*(m.val*(m.val*s))) = s
  rw [Quarter.square m (m.val*(m.val*s)),Quarter.square,neg_neg]

theorem negTwo : Two Reversal.negRow := Reversal.invariant_iff
theorem quarterTwo (m : Quarter.Mult) : Two (Quarter.perm m) := Quarter.invariant_iff m

end Order25.RowIncidence.Geometry.Cross
