module

public import Order25OrbitCrossScale

public section

/- Project the actual crossed substitution D(β k,α s), in this order.
   No enumeration of grids and no identification of a selected actor. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine

theorem tr_tr (b : Grid) : tr (tr b) = b := rfl

theorem face_tr (b : Grid) (s k : Five) : face (tr b) s k = face b k s := by
  simp only [tr,face,poly]
  ring

/-- Substitute ts + z in the row variable and project back to the nine mixed coefficients. -/
@[expose]
def left (t z : Five) (b : Grid) : Grid := tr (J t z b)
/-- Retain the mixed coefficients of the offset evaluated at (rk + z, ps + y). -/
@[expose]
def crossed (p y r z : Five) (b : Grid) : Grid := left p y (J r z b)

/-- The coefficient of k after substituting tk + z in the first argument of the offset. -/
def slope (b : Grid) (t z s : Five) : Five :=
  t*(2*z*poly b.1 s + 3*z^2*poly b.2.1 s + 4*z^3*poly b.2.2 s)

/-- Both discarded terms are displayed, not declared zero. -/
theorem on_face (b : Grid) (t z s k : Five) :
    face b (t*k+z) s = face (J t z b) s k + face b z s + slope b t z s*k := by
  simp only [J,right,tr,shift,face,slope,poly]
  ring

theorem on_left (b : Grid) (t z s k : Five) :
    face b (t*s+z) k = face (left t z b) s k + face b z k + slope b t z k*s := by
  rw [left,face_tr]
  exact on_face b t z k s

/-- A function of one field coordinate, such as a phase or an origin correction. -/
abbrev Lane := Five → Five
/-- Two rephasing functions and two shifts of the origins on the row and column cycles. -/
abbrev Four := Lane × Lane × Lane × Lane

/-- The offset f(s) + g(k) + kj(s) + sh(k) induced by four gauge functions. -/
@[expose]
def strip (c : Four) (s k : Five) : Five :=
  c.1 s + c.2.1 k + c.2.2.1 s*k + c.2.2.2 k*s

/-- The four gauge functions accounting for the affine terms lost in a crossed substitution. -/
def discarded (p y r z : Five) (b : Grid) : Four :=
  (fun s => face b z (p*s+y),fun k => face (J r z b) y k,
   fun s => slope b r z (p*s+y),fun k => slope (J r z b) p y k)

theorem projected (p y r z : Five) (b : Grid) (s k : Five) :
    face b (r*k+z) (p*s+y) =
      face (crossed p y r z b) s k + strip (discarded p y r z b) s k := by
  rw [on_face b r z (p*s+y) k,on_left (J r z b) p y s k]
  simp only [crossed,strip,discarded]
  ring

/-- Exact physical crossed equality with an ordered strip witness. -/
@[expose]
def Raw (p y r z : Five) (b : Grid) (c : Four) : Prop :=
  ∀ s k, face b s k - face b (r*k+z) (p*s+y) = strip c s k

theorem raw_iff (p y r z : Five) (b : Grid) :
    (∃ c, Raw p y r z b c) ↔ b = crossed p y r z b := by
  let v := discarded p y r z b
  constructor
  · rintro ⟨c,h⟩
    apply (strip_exact b (crossed p y r z b)).mp
    refine ⟨fun s => c.1 s+v.1 s,fun k => c.2.1 k+v.2.1 k,
      fun s => c.2.2.1 s+v.2.2.1 s,fun k => c.2.2.2 k+v.2.2.2 k,?_⟩
    intro s k
    calc
      _ = face b s k - face b (r*k+z) (p*s+y) + strip v s k := by
        rw [projected p y r z b s k]
        unfold v
        ring
      _ = _ := by rw [h s k]; unfold strip; ring
  · intro fixed
    refine ⟨(fun s => -v.1 s,fun k => -v.2.1 k,
              fun s => -v.2.2.1 s,fun k => -v.2.2.2 k),?_⟩
    intro s k
    rw [projected p y r z b s k,← fixed]
    simp only [v,strip]
    ring

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
