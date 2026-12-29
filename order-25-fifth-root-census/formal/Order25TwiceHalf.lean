module

public import Order25QuarterLines
public import Order25CycleKeys
import Order25CrossLines

/-! Count the direction assignments for the half turn in the doubling calculation. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Twice
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Reversal (choice bit bit_choice determine odd_choice oddRay)
open scoped Classical

/-- The row pullback is r(s)=2s. q is always the slope of the key, not of r. -/
abbrev paint := Quarter.image Quarter.twice
/-- Direction assignments preserved by doubling the row coordinate and scaling the fibre by q. -/
abbrev Pattern (q : F) := {L : Labels // ∀ k, paint (L (q*k)) = L k}
/-- The nonzero fibres share a direction whose value at two, multiplied by q, is one. -/
@[expose]
def Correct (q : F) (L : Labels) : Prop :=
  (∀ k : F, k ≠ 0 → L k = L 1) ∧ q*(L 1).val 2 = 1

theorem square (l : Line) : paint (paint l) = Reversal.image l := by
  change Cross.image (Quarter.perm Quarter.twice)
    (normal ((Quarter.perm Quarter.twice).trans l.val)) = normal (Reversal.negRow.trans l.val)
  rw [Cross.image_normal]
  apply congrArg normal
  apply Equiv.ext
  intro s
  exact congrArg l.val (Quarter.square Quarter.twice s)

theorem fourth (l : Line) : paint (paint (paint (paint l))) = l :=
  Cross.period_image _ (Cross.quarterPeriod Quarter.twice) l

theorem paint_iff (l : Line) : paint l = l ↔ oddRay l :=
  Quarter.invariant_iff Quarter.twice l

theorem paint_choice (b : Bool) : paint (choice b) = choice b :=
  (paint_iff _).mpr (odd_choice b)

theorem zero_ray {q : F} (L : Pattern q) : oddRay (L.val 0) := by
  have h := L.property 0
  rw [mul_zero] at h
  exact (paint_iff _).mp h

theorem all_odd (L : Pattern 4) (k : F) : oddRay (L.val k) := by
  have e : ∀ k : F, 4*(4*k) = k := by decide
  have h := L.property (4*k)
  rw [e] at h
  apply (Reversal.invariant_iff _).mp
  rw [← square,h]
  exact L.property k

theorem key_pair (L : Pattern 4) (k : F) : L.val (4*k) = L.val k :=
  ((paint_iff _).mpr (all_odd L _)).symm.trans (L.property k)

theorem no_correction (L : Pattern 4) : ¬ Correct 4 L.val := by
  intro h
  have slope_ne_one : ∀ b : Bool, (4:F)*(choice b).val 2 ≠ 1 := by decide
  apply slope_ne_one (bit (L.val 1))
  rw [determine _ (all_odd L 1)]
  exact h.2

/-- The orbit of a fibre under negation, indexed by zero and the two opposite pairs. -/
abbrev slot := Cycles.atSlot Cycles.half 0
/-- The representative zero, one or two of the chosen orbit under negation. -/
abbrev atKey := Cycles.atKey Cycles.half 0

theorem step_half (k : F) : Cycles.step Cycles.half 0 k = 4*k := by
  change 0 + (4:F)*(k-0) = _
  rw [zero_add,sub_zero]

/-- For slope four choose one odd direction per negation orbit of fibres. -/
def doubleLayout : (Fin 3 → Bool) ≃ Pattern 4 where
  toFun b := ⟨fun k => choice (b (slot k)),fun k => by
    have e : slot (4*k) = slot k := (congrArg slot (step_half k).symm).trans
      (Cycles.index_step Cycles.half 0 k)
    dsimp only
    rw [e,paint_choice]⟩
  invFun L j := bit (L.val (atKey j))
  left_inv b := by
    funext j
    change bit (choice (b (Cycles.atSlot Cycles.half 0 (Cycles.atKey Cycles.half 0 j)))) = b j
    rw [Cycles.index_repr,bit_choice]
  right_inv L := by
    apply Subtype.ext
    funext k
    have e := Cycles.recover Cycles.half 0 L.val
      (fun x => by rw [step_half]; exact key_pair L x)
    have h : L.val (atKey (slot k)) = L.val k := congrFun e k
    change choice (bit (L.val (atKey (slot k)))) = L.val k
    rw [h,determine _ (all_odd L k)]

theorem eight : Fintype.card (Pattern 4) = 8 := by
  have h := (Fintype.card_congr doubleLayout).symm
  rw [Fintype.card_fun,Fintype.card_fin,show Fintype.card Bool=2 by decide] at h
  exact h

end Order25.RowIncidence.Geometry.Twice
