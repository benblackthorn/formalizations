module

public import Order25GapPairStripMove
import Order25LinesChartGram
import Order25LinesEntries
import Mathlib.Algebra.Field.ZMod

public section

/- Both Gram directions on the same shifted-entry chart. The only
   change of a row coordinate here cancels the nonzero clock. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines
  (Chart A Gram tone tone_unit tone_fifth read_gram chart_rows chart_cols)
open scoped ComplexConjugate

/-- Evaluate the exceptional-profile exponents after scaling them by w. -/
@[expose]
def raw (d : Sheet) (w : F) : Square := fun i l => tone (w * matrix d i l)

theorem raw_entry (d : Sheet) (w : F) (i l : Axis) :
    raw d w i l = tone (w*(i.2*l.1 + l.2*port l.1 i.1 + place d (i.1,l.1))) := by
  change tone (w*(i.2*l.1+port l.1 i.1*l.2+place d (i.1,l.1))) = _
  rw [mul_comm (port l.1 i.1) l.2]

theorem raw_one (d : Sheet) : raw d 1 = entries phase (matrix d) := by
  funext i l
  change tone (1 * matrix d i l) = tone (matrix d i l)
  rw [one_mul]

private def rowUndo (w : F) (hw : w ≠ 0) : Equiv.Perm Axis where
  toFun i := (i.1,w⁻¹*i.2)
  invFun i := (i.1,w*i.2)
  left_inv i := by
    change (i.1,w*(w⁻¹*i.2))=i
    rw [← mul_assoc,mul_inv_cancel₀ hw,one_mul]
  right_inv i := by
    change (i.1,w⁻¹*(w*i.2))=i
    rw [← mul_assoc,inv_mul_cancel₀ hw,one_mul]

private def rayPerm (w : F) (hw : w ≠ 0) (k : F) : Equiv.Perm F where
  toFun s := w*port k s
  invFun s := port k (w⁻¹*s)
  left_inv s := by
    change port k (w⁻¹*(w*port k s)) = s
    rw [← mul_assoc,inv_mul_cancel₀ hw,one_mul,port_involution]
  right_inv s := by
    change w*port k (port k (w⁻¹*s)) = s
    rw [port_involution,← mul_assoc,mul_inv_cancel₀ hw,one_mul]

theorem grams (d : Sheet) (w : F) (hw : w ≠ 0) :
    Gram (raw d w) ∧ Gram (turn (raw d w)) := by
  let B : Chart := ⟨rayPerm w hw,fun k s => w*place d (s,k)⟩
  have read (i l : Axis) : raw d w (rowUndo w hw i) l = tone (A B i l) := by
    rw [raw_entry]
    change tone (w*(w⁻¹*i.2*l.1+l.2*port l.1 i.1+place d (i.1,l.1))) =
      tone (i.2*l.1+w*place d (i.1,l.1)+l.2*(w*port l.1 i.1))
    have clean : w*(w⁻¹*i.2*l.1)=i.2*l.1 := by
      rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ hw,one_mul]
    apply congrArg tone
    rw [mul_add,mul_add,clean]
    ring
  constructor
  · apply read_gram (R := rowUndo w hw) (S := Equiv.refl Axis)
      (a := fun _ => 0) (b := fun _ => 0) (chart_rows B)
    intro i l
    change raw d w (rowUndo w hw i) l = tone (A B i l + 0 + 0)
    rw [read,add_zero,add_zero]
  · apply read_gram (R := Equiv.refl Axis) (S := rowUndo w hw)
      (a := fun _ => 0) (b := fun _ => 0) (chart_cols B)
    intro l i
    change raw d w (rowUndo w hw i) l = tone (A B i l + 0 + 0)
    rw [read,add_zero,add_zero]

theorem shifted_gram (z : Params) : physicalB (shifted z) ∧ physicalR (shifted z) := by
  rw [← shifted_slot z]
  unfold physicalB physicalR
  rw [← raw_one]
  refine ⟨⟨fun i l => tone_fifth _,(grams _ 1 one_ne_zero).1⟩,?_⟩
  refine ⟨rise,fun _ => tone 0,fun j => tone j.1,
    fun _ => tone_unit _,fun _ => tone_unit _,⟨(1,0),(0,0),?_⟩,?_⟩
  · intro e
    exact one_ne_zero (LegendrePairs.Order25.Lines.tone_inj e)
  · intro i l
    rw [raw_entry,raw_entry,← LegendrePairs.Order25.Lines.tone_add,
      ← LegendrePairs.Order25.Lines.tone_add]
    apply congrArg tone
    change 1*((i.2+1)*l.1+l.2*port l.1 i.1+place (small z) (i.1,l.1)) =
      1*(i.2*l.1+l.2*port l.1 i.1+place (small z) (i.1,l.1))+0+l.1
    ring

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
