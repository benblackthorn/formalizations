module

public import Order25OrbitOrdinaryForms
import Order25OrbitAffineRanks

public section

/- Two genuine translations.  The inverse on the second variable is
   essential: the lower-left corner of the free grid is +c. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine.Plain

theorem translation_iff (x : Grid) :
    x=op 1 1 1 1 x ↔ left 1 1 x = right 1 (-1) x := by
  have step : right 1 (-1) (op 1 1 1 1 x) = left 1 1 x := by
    unfold op
    rw [commute,right_right]
    simp [right_id]
  constructor
  · intro h
    exact step.symm.trans (congrArg (right 1 (-1)) h).symm
  · intro h
    apply (rightEquiv 1 (-1) (by decide)).injective
    exact h.symm.trans step.symm

private theorem minus_cells : ∀ a b c : Five,
    shift 1 (-1) (a,b,c) = (a-3*b+c,b-4*c,c) := by decide

theorem comparison (a b c d e f g h i : Five) :
    ((a,b,c),(d,e,f),(g,h,i)) = op 1 1 1 1 ((a,b,c),(d,e,f),(g,h,i)) ↔
    (a+3*d+g=a-3*b+c ∧ b+3*e+h=b-4*c ∧ c+3*f+i=c) ∧
    (d+4*g=d-3*e+f ∧ e+4*h=e-4*f ∧ f+4*i=f) ∧
    (g=g-3*h+i ∧ h=h-4*i) := by
  rw [translation_iff,left,translation_cells]
  simp only [tr,right,minus_cells,Prod.mk.injEq]; simp

/-- Complete a prescribed first row to a grid fixed by simultaneous unit translations. -/
def fill (v : Triple) : Grid :=
  (v,(-v.2.1,2*v.2.2,0),(v.2.2,0,0))

theorem exact_fill (a b c : Five) :
    fill (a,b,c) = op 1 1 1 1 (fill (a,b,c)) := by
  apply (comparison a b c (-b) (2*c) 0 c 0 0).mpr
  have u := (show ∀ x y : Five, x+3*(-y)=x-3*y by decide) a b
  have v := (show ∀ x y : Five, x+3*(2*y)=x-4*y by decide) b c
  have w := (show ∀ x y : Five, x+4*y=x-3*(2*y) by decide) (-b) c
  simp only [u,v,w,mul_zero,add_zero,sub_zero]; simp

theorem recover (x : Grid) (hx : x=op 1 1 1 1 x) : fill x.1=x := by
  rcases x with ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩⟩
  obtain ⟨⟨aa,bb,cc⟩,⟨dd,_,ff⟩,⟨gg,_⟩⟩ := (comparison _ _ _ _ _ _ _ _ _).mp hx
  have I := (show ∀ v w : Five, v+4*w=v → w=0 by decide) f i ff
  rw [I,add_zero] at gg cc
  have H := (show ∀ v w : Five, v=v-3*w → w=0 by decide) g h gg
  have F := (show ∀ v w : Five, v+3*w=v → w=0 by decide) c f cc
  rw [H,add_zero] at bb
  have E := (show ∀ v w t : Five, v+3*w=v-4*t → w=2*t by decide) b e c bb
  rw [E,F,add_zero] at dd
  have G := (show ∀ v w t : Five, v+4*w=v-3*(2*t) → w=t by decide) d g c dd
  rw [G] at aa
  have D := (show ∀ v w t : Five, v+3*w=v-3*t → w= -t by decide)
    a d b (add_right_cancel aa)
  simp only [fill,D,E,F,G,H,I]

/-- The first row parametrizes all grids fixed by unit translations on both axes. -/
def free : Triple ≃ Fixed (op 1 1 1 1) where
  toFun v := ⟨fill v,exact_fill v.1 v.2.1 v.2.2⟩
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv x := Subtype.ext (recover x.val x.property)

theorem free_count : Fintype.card (Fixed (op 1 1 1 1)) = 125 := by
  rw [← Fintype.card_congr free]
  simp [Triple,ZMod.card]

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine.Plain
