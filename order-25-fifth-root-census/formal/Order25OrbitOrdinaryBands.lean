module

public import Order25OrbitAffineNormalize

public section

/- Ordinary affine fixed grids. The first pullback is a centred
   scaling. The second can be a scaling or a genuine translation. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine.Plain

/-- Coefficients fixed under multiplication by a. -/
abbrev Cell (a : Five) := {x : Five // x=a*x}
/-- A fixed coefficient has five choices at multiplier one and only zero otherwise. -/
@[expose]
def count (a : Five) : ℕ := if a=1 then 5 else 1

private theorem vanish : ∀ a x : Five, a≠1 → x=a*x → x=0 := by decide

/-- At multiplier one, forgetting the fixed point condition leaves an arbitrary field element. -/
def freeCell : Cell 1 ≃ Five where
  toFun x := x.val
  invFun x := ⟨x,(one_mul x).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- At any other multiplier, the unique fixed coefficient is zero. -/
def zeroCell (a : Five) (h : a≠1) : Cell a ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨0,(mul_zero a).symm⟩
  left_inv x := Subtype.ext (vanish a x.val h x.property).symm
  right_inv x := by cases x; rfl

theorem count_cell (a : Five) : Fintype.card (Cell a) = count a := by
  by_cases h : a=1
  · subst a
    rw [Fintype.card_congr freeCell]
    simp [Five,ZMod.card,count]
  · rw [Fintype.card_congr (zeroCell a h)]
    simp [count,h]

/-- Substitute tk + z for k in a coefficient row and scale the resulting triple by a. -/
@[expose]
def tile (a t z : Five) (x : Triple) : Triple :=
  let y := shift t z x
  (a*y.1,a*y.2.1,a*y.2.2)

/-- Coefficient rows unchanged by the scaled affine substitution. -/
abbrev Block (a t z : Five) := {x : Triple // x=tile a t z x}

theorem diagonal (a t : Five) (x : Triple) :
    x=tile a t 0 x ↔
      x.1=a*t^2*x.1 ∧ x.2.1=a*t^3*x.2.1 ∧ x.2.2=a*t^4*x.2.2 := by
  rcases x with ⟨i,j,k⟩
  simp [tile,shift,Prod.mk.injEq,mul_assoc]

/-- A pure dilation separates the three conditions with multipliers at², at³ and at⁴. -/
def diagonalForm (a t : Five) :
    Block a t 0 ≃ Cell (a*t^2) × Cell (a*t^3) × Cell (a*t^4) where
  toFun x :=
    let h := (diagonal a t x.val).mp x.property
    (⟨x.val.1,h.1⟩,⟨x.val.2.1,h.2.1⟩,⟨x.val.2.2,h.2.2⟩)
  invFun x :=
    ⟨(x.1.val,x.2.1.val,x.2.2.val),
      (diagonal a t _).mpr ⟨x.1.property,x.2.1.property,x.2.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem translated (a : Five) (x : Triple) :
    x=tile a 1 1 x ↔ x.1=a*x.1 ∧ x.2.1=0 ∧ x.2.2=0 := by
  rcases x with ⟨i,j,k⟩
  have cells : (i,j,k) = tile a 1 1 (i,j,k) ↔
      i=a*(i+3*j+k) ∧ j=a*(j+4*k) ∧ k=a*k := by
    simp [tile,shift,Prod.mk.injEq,show (6 : Five)=1 by decide]
  rw [cells]
  constructor
  · rintro ⟨ei,ej,ek⟩
    have zk : k=0 := by
      by_cases h : a=1
      · rw [h,one_mul] at ej
        exact (show ∀ v w : Five, v=v+4*w → w=0 by decide) j k ej
      · exact vanish a k h ek
    rw [zk,mul_zero,add_zero] at ej
    rw [zk,add_zero] at ei
    have zj : j=0 := by
      by_cases h : a=1
      · rw [h,one_mul] at ei
        exact (show ∀ v w : Five, v=v+3*w → w=0 by decide) i j ei
      · exact vanish a j h ej
    rw [zj,mul_zero,add_zero] at ei
    exact ⟨ei,zj,zk⟩
  · rintro ⟨hi,hj,hk⟩
    change i=a*i at hi
    change j=0 at hj
    change k=0 at hk
    exact ⟨by rw [hj,hk,mul_zero,add_zero,add_zero]; exact hi,
      by rw [hj,hk,mul_zero,add_zero,mul_zero],by rw [hk,mul_zero]⟩

/-- Under a unit translation with scale a, only the quadratic coefficient can survive. -/
def translationForm (a : Five) : Block a 1 1 ≃ Cell a where
  toFun x := ⟨x.val.1,((translated a _).mp x.property).1⟩
  invFun x := ⟨(x.val,0,0),(translated a _).mpr ⟨x.property,rfl,rfl⟩⟩
  left_inv x := by
    have h := ((translated a _).mp x.property).2
    exact Subtype.ext (Prod.ext rfl (Prod.ext h.1.symm h.2.symm))
  right_inv _ := rfl

/-- Count fixed coefficient rows, treating a nonzero translation separately from a dilation. -/
@[expose]
def bandCount (a t z : Five) : ℕ :=
  if t=1 ∧ z≠0 then count a else count (a*t^2)*(count (a*t^3)*count (a*t^4))

theorem count_band (a t z : Five) :
    Fintype.card (Block a t (offset t z)) = bandCount a t z := by
  by_cases h : t=1 ∧ z≠0
  · rw [bandCount,ite_eq_left h,offset,ite_eq_left h,h.1]
    exact (Fintype.card_congr (translationForm a)).trans (count_cell a)
  · rw [bandCount,ite_eq_right h,offset,ite_eq_right h,Fintype.card_congr (diagonalForm a t)]
    simp only [Fintype.card_prod,count_cell]

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine.Plain
