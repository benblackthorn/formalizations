module

public import Mathlib.Analysis.Real.Sqrt

public section

/- Ordered Cartesian coordinates. A proper move preserves both the
   real inner product and oriented volume on all inputs. -/
noncomputable section

namespace Butson.EightMoment.Rotation.Circles

/-- Points of real three-space with the three coordinates listed in order. -/
abbrev Point := ℝ × ℝ × ℝ

/-- First standard basis vector, fixed by the first circle of rotations. -/
@[expose] def e : Point := (1,0,0)
/-- Second standard basis vector, fixed by the second circle of rotations. -/
@[expose] def f : Point := (0,1,0)
/-- Third standard basis vector completing the positive orientation. -/
@[expose] def j : Point := (0,0,1)

/-- Euclidean inner product of two Cartesian points. -/
@[expose] def dot (x y : Point) : ℝ := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2

/-- Signed volume of the parallelepiped on three vectors. -/
@[expose] def volume (x y z : Point) : ℝ :=
  x.1*(y.2.1*z.2.2-y.2.2*z.2.1) +
  x.2.1*(y.2.2*z.1-y.1*z.2.2) +
  x.2.2*(y.1*z.2.1-y.2.1*z.1)

/-- A motion preserving the Euclidean inner product and the signed volume. -/
structure ProperMove (G : Point → Point) : Prop where
  /-- The dot product of every pair is preserved. -/
  metric : ∀ x y, dot (G x) (G y) = dot x y
  /-- The scalar triple product is preserved, including its sign. -/
  orientation : ∀ x y z, volume (G x) (G y) (G z) = volume x y z

theorem ProperMove.comp {G H : Point → Point} (h : ProperMove G) (k : ProperMove H) :
    ProperMove (G ∘ H) :=
  ⟨fun x y => (h.metric _ _).trans (k.metric x y),
   fun x y z => (h.orientation _ _ _).trans (k.orientation x y z)⟩

/-- Rotation fixing the first axis when `a,b` are the cosine and sine. -/
@[expose] def E (a b : ℝ) (x : Point) : Point :=
  (x.1,a*x.2.1-b*x.2.2,b*x.2.1+a*x.2.2)

/-- Rotation fixing the second axis when `a,b` are the cosine and sine. -/
@[expose] def F (a b : ℝ) (x : Point) : Point :=
  (a*x.1+b*x.2.2,x.2.1,-b*x.1+a*x.2.2)

variable {a b : ℝ}

theorem negUnit (h : a^2+b^2=1) : a^2+(-b)^2=1 := by rw [neg_sq,h]

theorem properE (h : a^2+b^2=1) : ProperMove (E a b) := by
  constructor
  · intro x y
    calc
      _ = x.1*y.1+(a^2+b^2)*(x.2.1*y.2.1+x.2.2*y.2.2) := by
        simp only [dot,E]
        ring
      _ = _ := by rw [h,one_mul]; unfold dot; ring
  · intro x y z
    calc
      _ = (a^2+b^2)*volume x y z := by simp only [volume,E]; ring
      _ = _ := by rw [h,one_mul]

theorem properF (h : a^2+b^2=1) : ProperMove (F a b) := by
  constructor
  · intro x y
    calc
      _ = x.2.1*y.2.1+(a^2+b^2)*(x.1*y.1+x.2.2*y.2.2) := by
        simp only [dot,F]
        ring
      _ = _ := by rw [h,one_mul]; unfold dot; ring
  · intro x y z
    calc
      _ = (a^2+b^2)*volume x y z := by simp only [volume,F]; ring
      _ = _ := by rw [h,one_mul]

theorem undoE (h : a^2+b^2=1) (x : Point) : E a (-b) (E a b x) = x := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · calc
      _ = (a^2+b^2)*x.2.1 := by simp only [E]; ring
      _ = _ := by rw [h,one_mul]
  · calc
      _ = (a^2+b^2)*x.2.2 := by simp only [E]; ring
      _ = _ := by rw [h,one_mul]

theorem undoF (h : a^2+b^2=1) (x : Point) : F a (-b) (F a b x) = x := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · calc
      _ = (a^2+b^2)*x.1 := by simp only [F]; ring
      _ = _ := by rw [h,one_mul]
  · calc
      _ = (a^2+b^2)*x.2.2 := by simp only [F]; ring
      _ = _ := by rw [h,one_mul]

theorem restoreE (h : a^2+b^2=1) (x : Point) : E a b (E a (-b) x) = x := by
  simpa only [neg_neg] using undoE (negUnit h) x

theorem restoreF (h : a^2+b^2=1) (x : Point) : F a b (F a (-b) x) = x := by
  simpa only [neg_neg] using undoF (negUnit h) x

end Butson.EightMoment.Rotation.Circles
