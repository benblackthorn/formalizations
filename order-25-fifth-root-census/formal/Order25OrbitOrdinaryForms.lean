module

public import Order25OrbitOrdinaryBands
import Order25OrbitAffineOrbit

public section

/- Independent changes at the two original axes.  Both unipotent
   substitutions are centred at step 1, never at step 0. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine.Plain

/-- Make independent affine substitutions ps + y and rk + z in the mixed coefficients. -/
@[expose]
def op (p y r z : Five) (x : Grid) : Grid :=
  left p y (right r z x)

/-- Transpose the coefficient grid to exchange the two variables. -/
def reflect : Grid ≃ Grid := ⟨tr,tr,tr_tr,tr_tr⟩

/-- Transposition identifies fixed grids for the two possible orders of the affine maps. -/
def exchange (p y r z : Five) : Fixed (op p y r z) ≃ Fixed (op r z p y) :=
  onFixed _ _ reflect (fun x => commute p y r z (tr x))

/-- For nonzero slopes, the two independent substitutions permute the coefficient grids. -/
def axes (p y r z : Five) (hp : p≠0) (hr : r≠0) : Grid ≃ Grid :=
  (rightEquiv r z hr).trans ((reflect.trans (rightEquiv p y hp)).trans reflect)

theorem transport (p y r z a b c d : Five) (h : p*b+y=a*offset p y+b)
    (k : r*d+z=c*offset r z+d) (x : Grid) :
    op a b c d (op p y r z x) =
      op p (offset p y) r (offset r z) (op a b c d x) := by
  unfold op
  rw [commute c d p y,commute r (offset r z) a b,left_left,left_left,
      right_right,right_right,h,k,mul_comm p a,mul_comm r c]

/-- Transport fixed grids to those with each offset normalized to zero or one. -/
def normalize (p y r z : Five) :
    Fixed (op p y r z) ≃ Fixed (op p (offset p y) r (offset r z)) :=
  onFixed _ _ (axes (scale p y) (centre p y) (scale r z) (centre r z)
    (align p y).1 (align r z).1)
    (transport p y r z _ _ _ _ (align p y).2 (align r z).2)

theorem rows_scale (p r z : Five) (x : Grid) :
    op p 0 r z x = (tile (p^2) r z x.1,tile (p^3) r z x.2.1,
      tile (p^4) r z x.2.2) := by
  simp [op,left,J,tr,right,shift,tile]

theorem fixed_rows (p r z : Five) (x : Grid) :
    x=op p 0 r z x ↔ x.1=tile (p^2) r z x.1 ∧
      x.2.1=tile (p^3) r z x.2.1 ∧ x.2.2=tile (p^4) r z x.2.2 := by
  rcases x with ⟨a,b,c⟩
  simp only [rows_scale,Prod.mk.injEq]

/-- With first offset zero, the rows are independent and scale by p², p³ and p⁴. -/
def rowsEquiv (p r z : Five) : Fixed (op p 0 r z) ≃
    Block (p^2) r z × Block (p^3) r z × Block (p^4) r z where
  toFun x :=
    let h := (fixed_rows p r z x.val).mp x.property
    (⟨x.val.1,h.1⟩,⟨x.val.2.1,h.2.1⟩,⟨x.val.2.2,h.2.2⟩)
  invFun x :=
    ⟨(x.1.val,x.2.1.val,x.2.2.val),
      (fixed_rows p r z _).mpr ⟨x.1.property,x.2.1.property,x.2.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Multiply the three row counts to count fixed grids with zero first offset. -/
@[expose]
def rowCount (p r z : Five) : ℕ :=
  bandCount (p^2) r z * (bandCount (p^3) r z * bandCount (p^4) r z)

theorem row_count (p r z : Five) :
    Fintype.card (Fixed (op p 0 r (offset r z))) = rowCount p r z := by
  rw [Fintype.card_congr (rowsEquiv p r (offset r z))]
  simp only [Fintype.card_prod,count_band,rowCount]

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine.Plain
