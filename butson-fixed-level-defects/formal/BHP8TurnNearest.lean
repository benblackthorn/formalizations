module

public import Mathlib.Analysis.Complex.Basic

public section

/- Elementary nearest-point argument on the unit circle.
   No compactness result, trigonometric argument or density premise. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.Turn

/-- Real coordinate pair representing a complex point in the plane. -/
abbrev P := ℝ × ℝ
/-- Squared Euclidean length equals one. -/
@[expose] def On (x : P) : Prop := x.1^2+x.2^2=1
/-- Product of planar coordinates using complex multiplication. -/
@[expose] def times (x y : P) : P := (x.1*y.1-x.2*y.2,x.2*y.1+x.1*y.2)
/-- Reflection across the real axis, inverse on the unit circle. -/
@[expose] def back (x : P) : P := (x.1,-x.2)
/-- Inner product measuring alignment of two unit-circle parameters. -/
@[expose] def score (x y : P) : ℝ := x.1*y.1+x.2*y.2
/-- Imaginary part of the first parameter times the conjugate of the second. -/
def cross (x y : P) : ℝ := x.2*y.1-x.1*y.2

/-- Unit-circle parameters containing one and closed under multiplication and inversion. -/
structure System (S : Set P) : Prop where
  /-- The identity angle belongs to the set. -/
  one : (1,0) ∈ S
  /-- All parameters have unit length. -/
  unit : ∀ x ∈ S, On x
  /-- Products of parameters stay in the set. -/
  compose : ∀ x ∈ S, ∀ y ∈ S, times x y ∈ S
  /-- The set contains the conjugate of each member. -/
  reverse : ∀ x ∈ S, back x ∈ S

theorem plus {x y : P} (h : On x) (k : On y) : On (times x y) := by
  unfold On at *
  calc
    _ = (x.1^2+x.2^2)*(y.1^2+y.2^2) := by simp only [times]; ring
    _ = 1 := by rw [h,k,one_mul]

theorem square {x y : P} (h : On x) (k : On y) : score x y ^ 2 + cross x y ^ 2 = 1 := by
  unfold On at h k
  calc
    _ = (x.1^2+x.2^2)*(y.1^2+y.2^2) := by unfold score cross; ring
    _ = 1 := by rw [h,k,one_mul]

theorem self {x : P} (h : On x) : score x x = 1 := by
  simpa only [score,On,pow_two] using h

theorem below {x y : P} (h : On x) (k : On y) (ne : x ≠ y) : score x y < 1 := by
  by_contra bad
  have a : 1 ≤ score x y := le_of_not_gt bad
  unfold score at a
  unfold On at h k
  have d : (x.1-y.1)*(x.1-y.1)=0 := by
    nlinarith only [h,k,a,sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]
  have b : (x.2-y.2)*(x.2-y.2)=0 := by
    nlinarith only [h,k,a,sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]
  exact ne (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp d).elim id id))
    (sub_eq_zero.mp ((mul_eq_zero.mp b).elim id id)))

private theorem repel {a b t w : ℝ} (d : a^2+b^2=1) (v : t^2+w^2=1)
    (hi : a<1) (lo : t<a) (up : a*t+b*w ≤ t) (down : a*t-b*w ≤ t) : False := by
  have pos : 0 < 1-a := sub_pos.mpr hi
  have nonneg : 0 ≤ t := by
    by_contra h
    have m := mul_neg_of_pos_of_neg pos (lt_of_not_ge h)
    nlinarith only [m,up,down]
  have m := mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr down)
  have eq : (t-(a*t+b*w))*(t-(a*t-b*w)) = (1-a)*(2*t^2-1-a) := by
    calc
      _ = (1-a)^2*t^2-b^2*w^2 := by ring
      _ = _ := by
        rw [show b^2=1-a^2 by linarith only [d],show w^2=1-t^2 by linarith only [v]]
        ring
  rw [eq] at m
  have bound : 0 ≤ 2*t^2-1-a := by
    by_contra bad
    exact (not_lt_of_ge m) (mul_neg_of_pos_of_neg pos (lt_of_not_ge bad))
  have cap := mul_nonneg nonneg (sub_nonneg.mpr (le_of_lt (lt_trans lo hi)))
  nlinarith only [bound,cap,lo,hi]

theorem nearest {S : Set P} (g : System S)
    (near : ∀ t : ℝ, t < 1 → ∃ d ∈ S, t < d.1 ∧ d.1 < 1)
    {p y : P} (hp : On p) (hy : y ∈ S) (best : ∀ x ∈ S, score p x ≤ score p y) :
    p = y := by
  by_contra different
  have h := g.unit _ hy
  obtain ⟨d,hd,lo,hi⟩ := near (score p y) (below hp h different)
  apply repel (a := d.1) (b := d.2) (g.unit d hd) (square hp h) hi lo
  · calc
      _ = score p (times d y) := by simp only [score,cross,times]; ring
      _ ≤ _ := best _ (g.compose _ hd _ hy)
  · calc
      _ = score p (times (back d) y) := by simp only [score,cross,times,back]; ring
      _ ≤ _ := best _ (g.compose _ (g.reverse _ hd) _ hy)

end Butson.EightMoment.Rotation.Circles.Turn
