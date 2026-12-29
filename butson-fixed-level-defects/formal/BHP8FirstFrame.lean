module

public import BHP8EulerFill
public import Mathlib.Analysis.Real.Sqrt

public section

/- First oblique frame: pole f and its exact perpendicular image.
   The transverse matrix of D in this frame is the positive E circle. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.First

/-- Positive sine of the first rotation with cosine `-2/3`. -/
def s : ℝ := Real.sqrt 5 / 3
/-- Scaled sine parameter of the auxiliary first-block rotation. -/
@[expose] def w : ℝ := Real.sqrt 115 / 8

theorem ss : s^2 = 5/9 := by
  unfold s
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  norm_num

theorem ww : w^2 = 115/64 := by
  unfold w
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 115)]
  norm_num

/-- Change from Cartesian coordinates to the first oblique frame. -/
@[expose] def make (x : Point) : Point :=
  let m := (-5/24)*x.2.1+s*w*x.2.2
  (m,x.1+m/5,w*x.2.1+(3*s/8)*x.2.2)

/-- Recover the Cartesian coordinates of a point in the first frame. -/
def read (x : Point) : Point :=
  (x.2.1-x.1/5, -x.1/5+(8/15)*w*x.2.2, (24/25)*s*w*x.1+s/5*x.2.2)

theorem read_make (x : Point) : read (make x) = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [read,make]; ring
  · simp only [read,make]; ring_nf; rw [ww]; ring
  · simp only [read,make]; ring_nf; rw [ss,ww]; ring

theorem make_read (x : Point) : make (read x) = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [read,make] <;>
    ring_nf <;> simp only [ss,ww] <;> ring

theorem metric (x y : Point) : form (-2/3) (-1/5) (make x) (make y) = 1 * dot x y := by
  simp only [form,make,dot]
  ring_nf
  simp only [ss,ww]
  ring

theorem oriented (x y z : Point) :
    volume (make x) (make y) (make z) = 15*s/8 * volume x y z := by
  simp only [volume,make]
  ring_nf
  rw [ww]
  ring

/-- First-block frame preserving the Cartesian metric with unit scale. -/
@[expose] def chart : Frame (-2/3) (-1/5) where
  xyz := ⟨make,read,read_make,make_read⟩
  scale := 1
  det := 15*s/8
  scale_ne := one_ne_zero
  det_ne := by
    have h : s ≠ 0 := by
      intro z
      have p := ss
      rw [z] at p
      norm_num at p
    exact div_ne_zero (mul_ne_zero (by norm_num) h) (by norm_num)
  metric := metric
  orientation := oriented

theorem poles : chart.xyz e = f ∧ chart.xyz f = (-5/24,-1/24,w) := by
  change make e = f ∧ make f = _
  norm_num [make,e,f]

theorem circle : (-2/3:ℝ)^2 + s^2 = 1 := by rw [ss]; norm_num

theorem letter : D (-2/3) (-1/5) = chart.push (E (-2/3) s) := by
  funext y
  obtain ⟨x,rfl⟩ := chart.xyz.surjective y
  rw [chart.push_at]
  change D (-2/3) (-1/5) (make x) = make (E (-2/3) s x)
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [D,turnD,make,E] <;> ring_nf <;> rw [ss] <;> ring

/-- Auxiliary rotation about the first axis with cosine `-1/24`. -/
@[expose] def pivot : Point ≃ Point := roundA (-2/3) (-1/5) (-1/24) w first_quadrature.1

theorem pivot_hit : pivot (chart.xyz e) = chart.xyz f := by
  rw [poles.1,poles.2]
  exact first_quadrature.2.1

theorem generate (S : Set (Point → Point))
    (closed : ∀ {g h}, g ∈ S → h ∈ S → g ∘ h ∈ S)
    (full : Whole chart S) (conj : ∀ g ∈ S, pivot ∘ (g ∘ pivot.symm) ∈ S)
    {G : Point → Point} (h : Direct (-2/3) (-1/5) G) : G ∈ S :=
  fill chart S closed full pivot (directA (-2/3) (-1/5) (-1/24) w first_quadrature.1)
    pivot_hit conj h

end Butson.EightMoment.Rotation.Circles.First
