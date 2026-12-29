module

public import BHP8EulerFill

import Mathlib.Analysis.Real.Sqrt

public section

/- Second oblique frame: the pole of A after D, its half-turn image,
   and their perpendicular. All three have squared length 32/9. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.Second

/-- Positive square root of two in the second rotation frame. -/
def u : ℝ := Real.sqrt 2
/-- Sine paired with cosine `-7/9` in the product of the two quarter-turns. -/
def s : ℝ := 4*u/9

theorem uu : u^2 = 2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

/-- Express Cartesian coordinates in the oblique frame for the second block. -/
@[expose] def make (x : Point) : Point :=
  (x.1+(5/3)*x.2.1-u/3*x.2.2,x.1-x.2.1+u*x.2.2,x.1-x.2.1-u*x.2.2)

/-- Recover Cartesian coordinates from the three second-block components. -/
def read (x : Point) : Point :=
  (3/8*x.1+3/8*x.2.1+x.2.2/4,3/8*x.1-x.2.1/8-x.2.2/4,u/4*(x.2.1-x.2.2))

theorem read_make (x : Point) : read (make x) = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [read,make]; ring
  · simp only [read,make]; ring
  · simp only [read,make]; ring_nf; rw [uu]; ring

theorem make_read (x : Point) : make (read x) = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [read,make] <;>
    ring_nf <;> rw [uu] <;> ring

theorem metric (x y : Point) : form 0 (1/3) (make x) (make y) = (32/9) * dot x y := by
  simp only [form,make,dot]
  ring_nf
  rw [uu]; ring

theorem oriented (x y z : Point) :
    volume (make x) (make y) (make z) = 16*u/3 * volume x y z := by
  simp only [volume,make]
  ring

/-- Oriented second-block frame with metric multiplier `32/9`. -/
@[expose] def chart : Frame 0 (1/3) where
  xyz := ⟨make,read,read_make,make_read⟩
  scale := 32/9
  det := 16*u/3
  scale_ne := by norm_num
  det_ne := by
    have h : u ≠ 0 := by
      intro z
      have p := uu
      rw [z] at p
      norm_num at p
    exact div_ne_zero (mul_ne_zero (by norm_num) h) (by norm_num)
  metric := metric
  orientation := oriented

theorem poles : chart.xyz e = pole ∧ chart.xyz f = (5/3,-1,-1) := by
  change make e = pole ∧ make f = _
  norm_num [make,e,f,pole]

theorem circle : (-7/9:ℝ)^2 + s^2 = 1 := by
  simp only [s,div_pow,mul_pow,uu]
  norm_num

theorem product : A 0 (1/3) ∘ D 0 (1/3) = chart.push (E (-7/9) s) := by
  funext y
  obtain ⟨x,rfl⟩ := chart.xyz.surjective y
  rw [chart.push_at]
  change A 0 (1/3) (D 0 (1/3) (make x)) = make (E (-7/9) s x)
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [A,D,turnA,turnD,make,E,s] <;> ring_nf <;> rw [uu] <;> ring

/-- Quarter-turn about the first axis for the second block's inner product. -/
@[expose] def quarter : Point ≃ Point := roundA 0 (1/3) 0 1 (by norm_num)
/-- Half-turn carrying the first frame pole to the second. -/
@[expose] def pivot : Point ≃ Point := quarter.trans quarter

theorem pivot_hit : pivot (chart.xyz e) = chart.xyz f := by
  rw [poles.1,poles.2]
  exact second_quadrature.2.2.2.1

theorem generate (S : Set (Point → Point))
    (closed : ∀ {g h}, g ∈ S → h ∈ S → g ∘ h ∈ S)
    (full : Whole chart S) (conj : ∀ g ∈ S, pivot ∘ (g ∘ pivot.symm) ∈ S)
    {G : Point → Point} (h : Direct 0 (1/3) G) : G ∈ S :=
  fill chart S closed full pivot ((direct_first 0 (1/3)).comp (direct_first 0 (1/3)))
    pivot_hit conj h

end Butson.EightMoment.Rotation.Circles.Second
