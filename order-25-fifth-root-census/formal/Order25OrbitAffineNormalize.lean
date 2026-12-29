module

public import Order25OrbitAffineProject

public section

/- Exact conjugacies on the ordered nine-cell grid. Normalization
   transports the solution sets; no division by a guessed group order. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine

theorem inv5 : ∀ t : Five, t ≠ 0 → t*t^3=1 := by decide

theorem shift_shift (p y r z : Five) (v : Triple) :
    shift p y (shift r z v) = shift (r*p) (r*y+z) v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [shift] <;> ring

theorem right_right (p y r z : Five) (b : Grid) :
    right p y (right r z b) = right (r*p) (r*y+z) b := by
  simp only [right,shift_shift]

theorem commute (p y r z : Five) (b : Grid) :
    right p y (left r z b) = left r z (right p y b) := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    simp only [right,left,J,tr,shift] <;> ring

theorem right_id (b : Grid) : right 1 0 b = b := by
  simp [right,shift]

/-- The invertible substitution in the fibre variable with inverse scale p³. -/
@[expose]
def rightEquiv (p y : Five) (hp : p≠0) : Grid ≃ Grid where
  toFun := right p y
  invFun := right (p^3) (-(p^3*y))
  left_inv b := by
    have hz : p * -(p^3*y)+y = 0 := by
      rw [mul_neg,← mul_assoc,inv5 p hp,one_mul]
      ring
    rw [right_right,inv5 p hp,hz,right_id]
  right_inv b := by
    rw [right_right,mul_comm (p^3) p,inv5 p hp]
    simp only [add_neg_cancel,right_id]

/-- Apply the same invertible affine substitution in each of the two variables. -/
def bothEquiv (p y : Five) (hp : p≠0) : Grid ≃ Grid :=
  let e : Grid ≃ Grid := ⟨tr,tr,tr_tr,tr_tr⟩
  ((e.trans (rightEquiv p y hp)).trans e).trans (rightEquiv p y hp)

theorem normalize_pair (p y r z : Five) (b : Grid) :
    right p y (crossed p y r z b) = J (r*p) (r*y+z) (right p y b) := by
  unfold crossed
  rw [commute]
  change left p y (right p y (right r z (tr b))) =
    right (r*p) (r*y+z) (left p y (tr b))
  rw [right_right,commute]

theorem normalize_both (p y t z w : Five) (align : t*y+z=p*w+y) (b : Grid) :
    right p y (left p y (J t z b)) = J t w (right p y (left p y b)) := by
  rw [commute]
  change left p y (right p y (right t z (tr b))) =
    right t w (left p y (right p y (tr b)))
  rw [commute t w,right_right,right_right,align,mul_comm t p]

/-- A conjugacy of grid maps identifies their two sets of fixed points. -/
def onFixed (f g : Grid → Grid) (e : Grid ≃ Grid)
    (h : ∀ b, e (f b) = g (e b)) : Fixed f ≃ Fixed g where
  toFun b := ⟨e b.val,(congrArg e b.property).trans (h b.val)⟩
  invFun b := ⟨e.symm b.val,by
    apply e.injective
    rw [h,e.apply_symm_apply]
    exact b.property⟩
  left_inv b := Subtype.ext (e.symm_apply_apply b.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)

/-- Reduce a crossed pair to a single affine substitution of slope rp and offset ry + z. -/
def pairEquiv (p y r z : Five) (hp : p ≠ 0) :
    Fixed (crossed p y r z) ≃ Fixed (J (r*p) (r*y+z)) :=
  onFixed _ _ (rightEquiv p y hp) (normalize_pair p y r z)

/-- Use z to normalize a nonzero translation and unit scale in every other case. -/
def scale (t z : Five) := if t=1 ∧ z≠0 then z else 1
/-- For slope different from one, the fixed point z/(1−t) serves as the new origin. -/
def centre (t z : Five) := if t=1 then 0 else z*(1-t)^3
/-- The normalized offset is one for a nonzero translation and zero for every other type. -/
@[expose]
def offset (t z : Five) : Five := if t=1 ∧ z≠0 then 1 else 0

theorem align : ∀ t z : Five, scale t z ≠ 0 ∧
    t*centre t z + z = scale t z * offset t z + centre t z := by decide

/-- Conjugate the fixed grids to the canonical offset while preserving the slope. -/
def centredEquiv (t z : Five) :
    Fixed (J t z) ≃ Fixed (J t (offset t z)) :=
  onFixed _ _ (bothEquiv (scale t z) (centre t z) (align t z).1)
    (normalize_both _ _ t z _ (align t z).2)

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
