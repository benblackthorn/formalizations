module

public import Order25OrbitAffineFrequencies

public section

/- The affine substitutions act by pullback on the ordered grid. Applying act b and then act a
substitutes b ∘ a in each coordinate. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
open TransposeJoin

/-- Independent affine substitutions for the row and fibre variables. -/
abbrev Pair := Aff × Aff

/-- Apply both affine substitutions to the mixed coefficient grid. -/
@[expose]
def act (a : Pair) (x : Grid) : Grid :=
  left a.1.1.val a.1.2 (right a.2.1.val a.2.2 x)

theorem transposed (x : Grid) : T (array x) = array (tr x) := by
  funext i j
  simp only [array,T,face_tr]
  ring

theorem swap_act (a : Pair) (x : Grid) :
    tr (act a x) = act (a.2,a.1) (tr x) :=
  commute a.1.1.val a.1.2 a.2.1.val a.2.2 (tr x)

theorem left_left (p y r z : Five) (x : Grid) :
    left p y (left r z x) = left (r*p) (r*y+z) x := by
  unfold left J
  rw [tr_tr,right_right]

/-- For a fixed inner pullback b, the variable outer label a goes to b∘a. -/
def leftLabel (b : Aff) : Aff ≃ Aff where
  toFun a := post a b
  invFun c :=
    (⟨c.1.val*b.1.val^3,
      (show ∀ x y : Five, x≠0 → y≠0 → x*y^3≠0 by decide)
        _ _ c.1.property b.1.property⟩,b.1.val^3*(c.2-b.2))
  left_inv a := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change b.1.val*a.1.val*b.1.val^3=a.1.val
      rw [mul_comm b.1.val a.1.val,mul_assoc,inv5 _ b.1.property,mul_one]
    · change b.1.val^3*(b.1.val*a.2+b.2-b.2)=a.2
      calc
        _ = b.1.val*b.1.val^3*a.2 := by ring
        _ = a.2 := by rw [inv5 _ b.1.property,one_mul]
  right_inv c := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change b.1.val*(c.1.val*b.1.val^3)=c.1.val
      rw [← mul_assoc,mul_comm b.1.val c.1.val,mul_assoc,inv5 _ b.1.property,mul_one]
    · change b.1.val*(b.1.val^3*(c.2-b.2))+b.2=c.2
      rw [← mul_assoc,inv5 _ b.1.property,one_mul,sub_add_cancel]

/-- Compose both affine labels with a fixed pair to permute the set of substitutions. -/
def rightShear (b : Pair) : Pair ≃ Pair where
  toFun a := (leftLabel b.1 a.1,leftLabel b.2 a.2)
  invFun a := ((leftLabel b.1).symm a.1,(leftLabel b.2).symm a.2)
  left_inv _ := Prod.ext ((leftLabel b.1).symm_apply_apply _) ((leftLabel b.2).symm_apply_apply _)
  right_inv _ := Prod.ext ((leftLabel b.1).apply_symm_apply _) ((leftLabel b.2).apply_symm_apply _)

theorem act_act (a b : Pair) (x : Grid) : act a (act b x) = act (rightShear b a) x := by
  unfold act
  rw [commute,left_left,right_right]; rfl

/-- The identity pair has unit slopes and both offsets zero. -/
def neutral : Pair := ((⟨1,by decide⟩,0),(⟨1,by decide⟩,0))

theorem act_neutral (x : Grid) : act neutral x = x := by
  change left 1 0 (right 1 0 x) = x
  rw [right_id,left,J,right_id,tr_tr]

/-- A pair of affine substitutions carries the first coefficient grid to the second. -/
@[expose]
def Related (x y : Grid) : Prop := ∃ a : Pair, act a x = y

theorem reverse {x y : Grid} (h : Related x y) : Related y x := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨(rightShear a).symm neutral,?_⟩
  rw [act_act,Equiv.apply_symm_apply,act_neutral]

/-- The orbit equivalence relation for independent affine changes on the two axes. -/
def rel : Setoid Grid where
  r := Related
  iseqv := by
    refine ⟨fun x => ⟨neutral,act_neutral x⟩,?_,?_⟩
    · intro x y h
      exact reverse h
    rintro x y z ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨rightShear a b,(act_act b a x).symm⟩

/-- Ordinary affine orbits of the nine mixed coefficients before adjoining transpose. -/
abbrev Classes := Quotient rel
/-- The orbit of a coefficient grid under both affine substitutions. -/
@[expose]
def cl (x : Grid) : Classes := Quotient.mk rel x

theorem same {x y : Grid} : cl x = cl y ↔ Related x y :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem within (a : Pair) (x : Grid) : cl (act a x) = cl x :=
  ((same (x:=x) (y:=act a x)).mpr ⟨a,rfl⟩).symm

theorem flip_same {x y : Grid} (h : cl x = cl y) : cl (tr x)=cl (tr y) := by
  obtain ⟨a,rfl⟩ := same.mp h
  rw [swap_act,within]

/-- Negate each of the four gauge functions to reverse its phase correction. -/
def absorb (v : Four) : Four :=
  (fun s => -v.1 s,fun k => -v.2.1 k,fun s => -v.2.2.1 s,fun k => -v.2.2.2 k)

theorem strip_absorb (v : Four) (s k : Five) : strip (absorb v) s k = -strip v s k := by
  simp only [strip,absorb]
  ring

theorem physical_image (a : Pair) (x : Grid) :
    Ordinary (T (array x)) (array (act a (tr x))) := by
  rcases a with ⟨⟨⟨p,hp⟩,y⟩,⟨⟨r,hr⟩,z⟩⟩
  let c := absorb (discarded p y r z x)
  change Ordinary (T (array x)) (array (crossed p y r z x))
  refine ⟨original p y r z hp hr c,?_⟩
  rintro ⟨s,u⟩ ⟨k,v⟩
  refine Eq.trans ?_ (entry p y r z hp hr x c s u k v).symm
  change u*k+s*v+face (crossed p y r z x) s k =
    u*k+s*v+face x (r*k+z) (p*s+y)+strip c s k
  unfold c
  rw [projected p y r z x s k,strip_absorb]
  ring

theorem physical_of_same {x y : Grid} (h : cl x = cl y) :
    Ordinary (array x) (array y) := by
  obtain ⟨a,rfl⟩ := same.mp h
  have e := physical_image a (tr x)
  rw [transposed,tr_tr] at e
  exact e

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
