module

public import Order25GapPairData
public import Order25LinesPhysical
import Order25LinesChartGram
import Mathlib.Algebra.Field.ZMod

public section

/- The chart coordinate correction is proved entrywise on the physical
   board and then undone by read_gram.  It is not a change of operand. -/
namespace LegendrePairs.Order25.FifthCensus.GapPair

open LegendrePairs.Order25.Lines
  (Chart A Gram tone tone_add tone_inj tone_unit tone_zero tone_fifth
   read_gram chart_rows chart_cols)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

export LegendrePairs.Order25.Lines (primitive)

theorem port_involution (k s : F) : port k (port k s) = s :=
  (show ∀ t x : F, port t (port t x) = x by decide) k s

private def slope (k u : F) (hu : u ≠ 0) : Equiv.Perm F where
  toFun s := u * port k s
  invFun x := port k (u⁻¹*x)
  left_inv s := by
    change port k (u⁻¹*(u*port k s)) = s
    rw [← mul_assoc,inv_mul_cancel₀ hu,one_mul,port_involution]
  right_inv x := by
    change u * port k (port k (u⁻¹*x)) = x
    rw [port_involution,← mul_assoc,mul_inv_cancel₀ hu,one_mul]

private def undo (u : F) (hu : u ≠ 0) : Equiv.Perm Axis where
  toFun i := (i.1,u⁻¹*i.2)
  invFun i := (i.1,u*i.2)
  left_inv i := by
    change (i.1,u*(u⁻¹*i.2)) = i
    rw [← mul_assoc,mul_inv_cancel₀ hu,one_mul]
  right_inv i := by
    change (i.1,u⁻¹*(u*i.2)) = i
    rw [← mul_assoc,inv_mul_cancel₀ hu,one_mul]

private def shape (b : Bool) (u : F) (hu : u ≠ 0) : Chart :=
  ⟨fun k => slope k u hu,fun k s => u*(tilt b*offset s k)⟩

private theorem undo_entry (b : Bool) (u : F) (hu : u ≠ 0) (i j : Axis) :
    board b u (undo u hu i) j = tone (A (shape b u hu) i j) := by
  change tone (u*(u⁻¹*i.2*j.1+j.2*port j.1 i.1+tilt b*offset i.1 j.1)) =
    tone (i.2*j.1+u*(tilt b*offset i.1 j.1)+j.2*(u*port j.1 i.1))
  have hz : u*(u⁻¹*i.2*j.1) = i.2*j.1 := by
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ hu,one_mul]
  apply congrArg tone
  rw [mul_add,mul_add,hz]
  ring

theorem both_grams (b : Bool) (u : F) (hu : u ≠ 0) :
    Gram (board b u) ∧ Gram (turn (board b u)) := by
  let B := shape b u hu
  constructor
  · apply read_gram (R := undo u hu) (S := Equiv.refl Axis)
      (a := fun _ => 0) (b := fun _ => 0) (chart_rows B)
    intro i j
    change board b u (undo u hu i) j = tone (A (shape b u hu) i j + 0 + 0)
    rw [undo_entry,add_zero,add_zero]
  · apply read_gram (R := Equiv.refl Axis) (S := undo u hu)
      (a := fun _ => 0) (b := fun _ => 0) (chart_cols B)
    intro j i
    change board b u (undo u hu i) j = tone (A (shape b u hu) i j + 0 + 0)
    rw [undo_entry,add_zero,add_zero]

/-- Shift each row by one position within its translation cycle. -/
@[expose]
def rise : Equiv.Perm Axis where
  toFun i := (i.1,i.2+1)
  invFun i := (i.1,i.2-1)
  left_inv i := by change (i.1,i.2+1-1)=i; simp
  right_inv i := by change (i.1,i.2-1+1)=i; simp

theorem row_translation (b : Bool) (u : F) (hu : u ≠ 0) :
    translates (board b u) := by
  refine ⟨rise,fun _ => tone 0,fun j => tone (u*j.1),
    fun _ => tone_unit _,fun _ => tone_unit _,⟨(1,0),(0,0),?_⟩,?_⟩
  · intro h
    have e : u*1 = u*0 := tone_inj h
    rw [mul_one,mul_zero] at e
    exact hu e
  · intro i j
    change tone (u*((i.2+1)*j.1+j.2*port j.1 i.1+tilt b*offset i.1 j.1)) =
      tone (u*(i.2*j.1+j.2*port j.1 i.1+tilt b*offset i.1 j.1))*tone 0*tone (u*j.1)
    rw [← tone_add,← tone_add]
    exact congrArg tone (by ring)

theorem borders (b : Bool) (u : F) :
    (∀ i, board b u i origin = 1) ∧ (∀ j, board b u origin j = 1) := by
  have hz : ∀ k : F, port k 0 = 0 := by decide
  have left (k : F) : offset 0 k = 0 := (show ∀ y : F, offset 0 y = 0 by decide) k
  have right (s : F) : offset s 0 = 0 := (show ∀ x : F, offset x 0 = 0 by decide) s
  constructor
  · rintro ⟨s,z⟩
    simp [origin,board,digit,right,tone_zero]
  · rintro ⟨k,y⟩
    simp [origin,board,digit,left,hz,tone_zero]

theorem input (b : Bool) : physical b := by
  intro u hu
  obtain ⟨r,c⟩ := both_grams b u hu
  have fifth (i j : Axis) : board b u i j ^ 5 = 1 := by
    change tone (u*digit b i j) ^ 5 = 1
    rw [tone_fifth]
  exact ⟨⟨⟨fifth,r⟩,row_translation b u hu⟩,c,borders b u⟩

theorem fixed_input : IsPrimitiveRoot root 5 ∧ ∀ b : Bool, physical b :=
  ⟨primitive,input⟩

end LegendrePairs.Order25.FifthCensus.GapPair
