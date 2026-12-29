module

public import Order25OrbitPointwise
public import Order25CrossedAffineData

public section

/- The mixed cells have degrees 2, 3 and 4 in each variable, giving nine coefficients in the
original labels. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
open TransposeJoin

/-- Evaluate the quadratic, cubic and quartic terms of a univariate polynomial. -/
@[expose]
def poly (p : Triple) (x : Five) : Five :=
  p.1*x^2 + p.2.1*x^3 + p.2.2*x^4

/-- Evaluate the nine mixed monomials, with row degree first and fibre degree second. -/
@[expose]
def face (b : Grid) (s k : Five) : Five :=
  poly (poly b.1 k,poly b.2.1 k,poly b.2.2 k) s

/-- The constant-profile table with bilinear terms ak + st and the nine-term offset. -/
@[expose]
def array (b : Grid) : Table := fun i j =>
  i.2*j.1 + i.1*j.2 + face b i.1 j.1

/-- Evaluate the old face at (−k,s).
    The minus sign is on the degree-three COLUMN, not the row. -/
def turn (b : Grid) : Grid :=
  ((b.1.1,-b.2.1.1,b.2.2.1),
   (b.1.2.1,-b.2.1.2.1,b.2.2.2.1),
   (b.1.2.2,-b.2.1.2.2,b.2.2.2.2))

theorem turn_face (b : Grid) (s k : Five) :
    face (turn b) s k = face b (-k) s := by
  simp only [face,poly,turn]
  ring

/-- Negate the position within each row cycle. -/
def rowFlip : Equiv.Perm Site where
  toFun i := (i.1,-i.2)
  invFun i := (i.1,-i.2)
  left_inv i := by simp
  right_inv i := by simp

/-- Negate the fibre coordinate while retaining the position within that fibre. -/
def colFlip : Equiv.Perm Site where
  toFun j := (-j.1,j.2)
  invFun j := (-j.1,j.2)
  left_inv j := by simp
  right_inv j := by simp

/-- The simultaneous sign changes in the inner row and outer column coordinates with zero phases. -/
def actor : Move := ⟨rowFlip,colFlip,fun _ => 0,fun _ => 0⟩

theorem pulled (b : Grid) : Reads actor (T (array b)) (array (turn b)) := by
  intro i j
  change i.2*j.1 + i.1*j.2 + face (turn b) i.1 j.1 =
    j.2*i.1 + (-j.1)*(-i.2) + face b (-j.1) i.1 + 0 + 0
  rw [turn_face]
  ring

/-- Three scalar probes after removing a univariate affine part. -/
private theorem no_affine (p : Triple) (r t : Five)
    (h : ∀ x, poly p x = r + t*x) : p = (0,0,0) := by
  have z : r = 0 := by simpa [poly] using (h 0).symm
  subst r
  obtain ⟨a,b,c⟩ := p
  let E (x : Five) := poly (a,b,c) x - poly (a,b,c) 1 * x
  have vanish (x : Five) : E x = 0 := by
    dsimp only [E]
    rw [h x,h 1]
    ring
  have five : (5 : Five) = 0 := by decide
  have ha : a = 0 := by
    calc
      a = E 2 + E (-2) - E (-1) - 5*(a+6*c) := by dsimp only [E,poly]; ring
      _ = 0 := by rw [vanish 2,vanish (-2),vanish (-1),five]; ring
  have hb : b = 0 := by
    calc
      b = 3*E 2 + 2*E (-2) + E (-1) - 5*(4*a+b+16*c) := by
        dsimp only [E,poly]; ring
      _ = 0 := by rw [vanish 2,vanish (-2),vanish (-1),five]; ring
  have hc : c = 0 := by
    calc
      c = 3*E (-1) - a - 5*(a+c) := by dsimp only [E,poly]; ring
      _ = 0 := by rw [vanish (-1),five,ha]; ring
  exact Prod.ext ha (Prod.ext hb hc)

private def remove (f : Five → Five) (k : Five) :=
  f k - f 0 - (f 1 - f 0)*k

private def band (p q : Triple) := remove (fun k => poly p k - poly q k)

private theorem recover {p q : Triple} (h : ∀ k, band p q k = 0) : p = q := by
  let d : Triple := (p.1-q.1,p.2.1-q.2.1,p.2.2-q.2.2)
  let f := fun k => poly p k - poly q k
  have e : d = (0,0,0) := by
    apply no_affine d (f 0) (f 1 - f 0)
    intro x
    have hx : f x - f 0 = (f 1 - f 0)*x := sub_eq_zero.mp (h x)
    calc
      _ = f x := by simp only [poly,d,f]; ring
      _ = _ := by rw [← hx]; ring
  exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst e))
    (Prod.ext (sub_eq_zero.mp (congrArg (fun z : Triple => z.2.1) e))
      (sub_eq_zero.mp (congrArg (fun z : Triple => z.2.2) e)))

/-- The two phase polynomials differ by a sum of terms affine in at least one variable. -/
@[expose]
def strips (b c : Grid) : Prop :=
  ∃ R C L M : Five → Five, ∀ s k,
    face b s k - face c s k = R s + C k + L s*k + M k*s

/-- Equality modulo all four removable strips is literal here. -/
theorem strip_exact (b c : Grid) : strips b c ↔ b = c := by
  constructor
  · rintro ⟨R,C,L,M,h⟩
    have e (k : Five) :
        (band b.1 c.1 k,band b.2.1 c.2.1 k,band b.2.2 c.2.2 k) = ((0,0,0) : Triple) := by
      apply no_affine _ (remove C k) (remove M k)
      intro s
      calc
        _ = remove (fun j => face b s j - face c s j) k := by
          simp only [band,remove,face,poly]
          ring
        _ = _ := by simp only [remove,h]; ring
    exact Prod.ext (recover (fun k => congrArg Prod.fst (e k)))
      (Prod.ext (recover (fun k => congrArg (fun z : Triple => z.2.1) (e k)))
        (recover (fun k => congrArg (fun z : Triple => z.2.2) (e k))))
  · rintro rfl
    exact ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,by intros; simp⟩

/-- Inverting the turn preserves every fixed grid but changes labelled images. -/
def opposite (b : Grid) : Grid :=
  ((b.1.1,b.2.1.1,b.2.2.1),
   (-b.1.2.1,-b.2.1.2.1,-b.2.2.2.1),
   (b.1.2.2,b.2.1.2.2,b.2.2.2.2))

theorem inverse_turn (b : Grid) :
    opposite (turn b) = b ∧ turn (opposite b) = b := by
  constructor <;> simp only [opposite,turn,neg_neg]

theorem fixed_blind (b : Grid) : b = turn b ↔ b = opposite b := by
  constructor
  · intro h
    exact ((congrArg opposite h).trans (inverse_turn b).1).symm
  · intro h
    exact ((congrArg turn h).trans (inverse_turn b).2).symm

/-- The coefficient grid for the phase s²k³ used to test the coordinate exchange. -/
def probe : Grid := ((0,1,0),(0,0,0),(0,0,0))

theorem original_probe :
    (turn probe).2.1.1 = 1 ∧ (opposite probe).2.1.1 = -1 ∧
    ¬ Reads actor (T (array probe)) (array (opposite probe)) := by
  refine ⟨rfl,rfl,?_⟩
  intro h
  have bad := (h (1,0) (1,0)).trans ((pulled probe (1,0) (1,0)).symm)
  exact (show array (opposite probe) (1,0) (1,0) ≠
    array (turn probe) (1,0) (1,0) by decide) bad

/-- Advance one position along every row cycle. -/
def advance : Equiv.Perm Site where
  toFun i := (i.1,i.2+1)
  invFun i := (i.1,i.2-1)
  left_inv i := by simp
  right_inv i := by simp

private theorem advance_ne (a : Site) : advance a ≠ a := by
  intro h
  exact (show ∀ x : Five, x+1 ≠ x by decide) a.2 (congrArg Prod.snd h)

private theorem bit {A : Table} {a d : Site} (h : RowLive A a d) :
    signal A a d = true := by
  obtain ⟨p,hp⟩ := h
  have f : Partner A a d := ⟨p.val.rows a,hp,(atRow a p).property⟩
  simp [signal,f]

theorem both (b : Grid) (a d : Site) :
    verdict (array b) a d = (true,true) ∧
    RowLive (array b) a d ∧ ColumnLive (array b) a d := by
  have hr : RowLive (array b) a d := by
    refine ⟨⟨⟨advance,Equiv.refl Site,fun _ => -d.1,fun j => d.1-j.1⟩,
      ?_,rfl,sub_self _⟩,advance_ne a⟩
    intro i j
    change array b i j = array b (i.1,i.2+1) j + -d.1 + (d.1-j.1)
    simp only [array]
    ring
  have hc : ColumnLive (array b) a d := by
    refine ⟨⟨⟨Equiv.refl Site,advance,fun i => a.1-i.1,fun _ => -a.1⟩,
      ?_,rfl,sub_self _⟩,advance_ne d⟩
    intro i j
    change array b i j = array b i (j.1,j.2+1) + (a.1-i.1) + -a.1
    simp only [array]
    ring
  exact ⟨Prod.ext (bit hr) (bit ((flipped_live _ _ _).mpr hc)),hr,hc⟩

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
