module

public import Cyc22EraseFourWeights

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover

variable {q : ℂ} {w : MapKey} {p : LayerPair} {y z : Line} {c a b d : Key}

/-- The rational rank obstruction uses no assumption on the complex weights. -/
theorem Slot.gap_zero (h : Slot q w p y z) (hq : IsPrimitiveRoot q 22)
    (s : Slots p c a b d) : gap q w y z = 0 := by
  obtain ⟨scale,li⟩ := sparse hq w p.1 s.size
  by_contra ne
  let v := -(scale*tau q w) / gap q w y z
  have mv : v * gap q w y z = -(scale*tau q w) := div_mul_cancel₀ _ ne
  apply rank_three s.size li (v*z (fld a)) (v*z (fld b)) (v*z (fld d))
  intro T ha hb hd i
  have hc : v*z (fld c) ∈ T := by
    have e : v*z (fld c) = -(v*z (fld a)+v*z (fld b)+v*z (fld d)) := by
      apply eq_neg_of_add_eq_zero_left
      calc
        _ = v * (z (fld c) + z (fld a) + z (fld b) + z (fld d)) := by ring
        _ = 0 := by rw [h.mass s, mul_zero]
    rw [e]
    exact T.neg_mem (T.add_mem (T.add_mem ha hb) hd)
  have e : scale * Sound.wave q w (-fld i.val) = v * rowForm c a b d i.val z := by
    apply mul_right_cancel₀ ne
    calc
      _ = scale * (gap q w y z * Sound.wave q w (-fld i.val)) := by ring
      _ = scale * -(tau q w * rowForm c a b d i.val z) := by
        have zrow := h.row_eq hq s _ i.property
        rw [add_comm] at zrow
        rw [eq_neg_of_add_eq_zero_left zrow]
      _ = (v*gap q w y z)*rowForm c a b d i.val z := by rw [mv]; ring
      _ = _ := by ring
  change scale * Sound.wave q w (-fld i.val) ∈ T
  rw [e]
  have expand : v * rowForm c a b d i.val z =
      Q i.val c * (v*z (fld c)) + Q i.val a * (v*z (fld a)) +
      Q i.val b * (v*z (fld b)) + Q i.val d * (v*z (fld d)) := by
    unfold rowForm
    ring
  rw [expand]
  exact T.add_mem (T.add_mem (T.add_mem (signed_mem T hc _ _) (signed_mem T ha _ _))
    (signed_mem T hb _ _)) (signed_mem T hd _ _)

theorem Slot.contact (h : Slot q w p y z) (hq : IsPrimitiveRoot q 22)
    (s : Slots p c a b d) : Contact p := by
  have zero := h.gap_zero hq s
  refine ⟨c,a,b,d,z (fld c),z (fld a),z (fld b),z (fld d),s,h.mass s,?_,?_⟩
  · rintro ⟨u,v,g,k⟩
    have vanish (i : F) : z i = 0 := by
      by_cases inside : (show Key from i) ∈ p.2
      · have hits : i = fld c ∨ i = fld a ∨ i = fld b ∨ i = fld d :=
          short_labels s i inside
        rcases hits with h₁ | h₂ | h₃ | h₄
        · exact (congrArg z h₁).trans u
        · exact (congrArg z h₂).trans v
        · exact (congrArg z h₃).trans g
        · exact (congrArg z h₄).trans k
      · exact h.off i inside
    refine h.active ⟨?_,vanish⟩
    intro i
    have e := h.equation hq i
    simp only [vanish, zero_mul, Finset.sum_const_zero, zero, add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · intro i hi
    have e := h.row_eq hq s i hi
    rw [zero, zero_mul, add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (tau_ne hq w)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
end
