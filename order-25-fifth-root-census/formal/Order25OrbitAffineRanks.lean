module

public import Order25OrbitAffineNormalize

public section

/- Four explicit parametrizations on the five centred representatives.
   The only finite scalar checks below use at most three F₅ variables.
   No matrix space or solution space is enumerated. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine

private def fromFree {V : Type} (t z : Five) (put : V → Grid) (get : Grid → V)
    (fixed : ∀ v, put v = J t z (put v))
    (read : ∀ v, get (put v) = v)
    (recover : ∀ x, x = J t z x → put (get x) = x) :
    V ≃ Fixed (J t z) where
  toFun v := ⟨put v,fixed v⟩
  invFun x := get x.val
  left_inv := read
  right_inv x := Subtype.ext (recover x.val x.property)

private theorem scale_cells {t a b c d e f g h i : Five}
    (eq : ((a,b,c),(d,e,f),(g,h,i)) = J t 0 ((a,b,c),(d,e,f),(g,h,i))) :
    (a=t^2*a ∧ b=t^3*d ∧ c=t^4*g) ∧
    (d=t^2*b ∧ e=t^3*e ∧ f=t^4*h) ∧
    (g=t^2*c ∧ h=t^3*f ∧ i=t^4*i) := by
  simpa [J,right,tr,shift,Prod.mk.injEq] using eq

/-- Fill a symmetric three by three coefficient grid from six independent entries. -/
@[expose]
def identityGrid (v : Triple × Triple) : Grid :=
  (v.1,(v.1.2.1,v.2.1,v.2.2.1),(v.1.2.2,v.2.2.1,v.2.2.2))


/-- Six freely chosen coefficients parametrize the grids fixed by transpose alone. -/
def identityFree : (Triple × Triple) ≃ Fixed (J 1 0) := by
  refine fromFree 1 0 identityGrid
    (fun x => (x.1,x.2.1.2.1,x.2.1.2.2,x.2.2.2.2)) ?_ (fun _ => rfl) ?_
  · intro v
    rw [J,right_id]; rfl
  · rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩⟩ eq
    obtain ⟨_,⟨dd,_,_⟩,⟨gg,hh,_⟩⟩ := scale_cells eq
    simp only [one_pow,one_mul] at dd gg hh
    simp only [identityGrid,dd,gg,hh]

theorem translation_cells (a b c d e f g h i : Five) :
    J 1 1 ((a,b,c),(d,e,f),(g,h,i)) =
      ((a+3*d+g,d+4*g,g),(b+3*e+h,e+4*h,h),(c+3*f+i,f+4*i,i)) := by
  simp [J,tr,right,shift,show (6 : Five) = 1 by decide]

/-- The grid fixed by transpose followed by unit translation with two prescribed coefficients. -/
@[expose]
def translationGrid (v : Five × Five) : Grid :=
  ((v.1,-v.2,2*v.2),(v.2,-v.2,0),(2*v.2,0,0))


/-- The crossed unit translation leaves two free coefficients. -/
def translationFree : (Five × Five) ≃ Fixed (J 1 1) := by
  refine fromFree 1 1 translationGrid (fun x => (x.1.1,x.2.1.1)) ?_
    (fun _ => rfl) ?_
  · rintro ⟨a,d⟩
    change ((a,-d,2*d),(d,-d,0),(2*d,0,0)) =
      J 1 1 ((a,-d,2*d),(d,-d,0),(2*d,0,0))
    rw [translation_cells]
    obtain ⟨a0,b0,d0⟩ := (show ∀ x : Five, 3*x+2*x=0 ∧
      x+4*(2*x) = -x ∧ -x+3*(-x)=x by decide) d
    simp only [mul_zero,add_zero,add_assoc,a0,b0,d0]
  · rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩⟩ eq
    rw [translation_cells] at eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨⟨aa,bb,cc⟩,⟨dd,ee,ff⟩,⟨gg,_,_⟩⟩ := eq
    have G := (show ∀ x y z : Five, x=x+3*y+z → z=2*y by decide) a d g aa
    have H := (show ∀ x y : Five, x=x+4*y → y=0 by decide) e h ee
    rw [cc,ff,H] at gg
    have I : i=0 := (show ∀ x y : Five, x=x+3*0+y → y=0 by decide) g i gg
    rw [G] at bb
    have B : b = -d := bb.trans
      ((show ∀ x : Five, x+4*(2*x) = -x by decide) d)
    rw [B,H] at dd
    have E := (show ∀ x y : Five, x = -x+3*y+0 → y = -x by decide) d e dd
    simp only [translationGrid,B,E,cc,G,ff,H,I]

/-- The symmetric grid supported on the four even-degree positions with three free coefficients. -/
@[expose]
def reflectionGrid (v : Triple) : Grid :=
  ((v.1,0,v.2.1),(0,0,0),(v.2.1,0,v.2.2))


/-- The crossed reflection fixes exactly the grids parametrized by three coefficients. -/
def reflectionFree : Triple ≃ Fixed (J 4 0) := by
  refine fromFree 4 0 reflectionGrid (fun x => (x.1.1,x.1.2.2,x.2.2.2.2)) ?_
    (fun _ => rfl) ?_
  · intro v
    simp [J,tr,right,shift,reflectionGrid,show (4 : Five)^2=1 by decide,
      show (4 : Five)^4=1 by decide]
  · rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩⟩ eq
    obtain ⟨⟨_,bb,_⟩,⟨dd,ee,ff⟩,⟨gg,hh,_⟩⟩ := scale_cells eq
    have odd := (show ∀ x y : Five, x=4^3*y → y=4^2*x → x=0 ∧ y=0 by decide) b d bb dd
    have mid := (show ∀ x : Five, x=4^3*x → x=0 by decide) e ee
    have last := (show ∀ x y : Five, x=4^4*y → y=4^3*x → x=0 ∧ y=0 by decide) f h ff hh
    have same : g=c := gg.trans ((show ∀ x : Five, 4^2*x=x by decide) c)
    simp only [reflectionGrid,odd.1,odd.2,mid,last.1,last.2,same]

/-- A grid supported on the coefficient of s⁴k⁴. -/
@[expose]
def fourthGrid (a : Five) : Grid := ((0,0,0),(0,0,0),(0,0,a))


/-- For slopes two and three the only free coefficient in a fixed grid is that of s⁴k⁴. -/
def fourthFree (t : Five) (ht : t=2 ∨ t=3) : Five ≃ Fixed (J t 0) := by
  refine fromFree t 0 fourthGrid (fun x => x.2.2.2.2) ?_ (fun _ => rfl) ?_
  · intro v
    have pow4 := (show ∀ r : Five, r=2 ∨ r=3 → r^4=1 by decide) t ht
    simp [fourthGrid,J,right,tr,shift,pow4]
  · rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩⟩ eq
    obtain ⟨⟨aa,bb,cc⟩,⟨dd,ee,ff⟩,⟨gg,hh,_⟩⟩ := scale_cells eq
    have A := (show ∀ r x : Five, r=2 ∨ r=3 → x=r^2*x → x=0 by decide) t a ht aa
    have E := (show ∀ r x : Five, r=2 ∨ r=3 → x=r^3*x → x=0 by decide) t e ht ee
    have X := (show ∀ r x y : Five, r=2 ∨ r=3 → x=r^3*y → y=r^2*x →
      x=0 ∧ y=0 by decide) t b d ht bb dd
    have Y := (show ∀ r x y : Five, r=2 ∨ r=3 → x=r^4*y → y=r^2*x →
      x=0 ∧ y=0 by decide) t c g ht cc gg
    have Z := (show ∀ r x y : Five, r=2 ∨ r=3 → x=r^4*y → y=r^3*x →
      x=0 ∧ y=0 by decide) t f h ht ff hh
    simp only [fourthGrid,A,E,X.1,X.2,Y.1,Y.2,Z.1,Z.2]

/-- Read the physical grid of a centred fixed-point parametrization
without exposing the private equivalence constructor. -/
theorem identityFree_val (v : Triple × Triple) :
    (identityFree v).val = identityGrid v := by rfl

theorem translationFree_val (v : Five × Five) :
    (translationFree v).val = translationGrid v := by rfl

theorem reflectionFree_val (v : Triple) :
    (reflectionFree v).val = reflectionGrid v := by rfl

theorem fourthFree_val (t : Five) (ht : t=2 ∨ t=3) (v : Five) :
    (fourthFree t ht v).val = fourthGrid v := by rfl

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
