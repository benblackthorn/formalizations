module

public import BHP8EulerPlane

public section

/- Coordinates (e,f,j), j = sqrt(1-c²) (e × f).
   "r" is cosine; w times sqrt(1-c²) is sine. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles

/-- Bilinear form of the two oblique unit axes and their scaled transverse direction. -/
@[expose] def form (c t : ℝ) (x y : Point) : ℝ :=
  x.1*y.1+x.2.1*y.2.1+t*(x.1*y.2.1+x.2.1*y.1)+(1-c^2)*(1-t^2)*x.2.2*y.2.2

/-- Rotation about the first oblique axis with parameters `r,w`. -/
@[expose] def turnA (c t r w : ℝ) (x : Point) : Point :=
  (x.1+((1-r)*t)*x.2.1+(((1-c^2)*t)*w)*x.2.2,
   r*x.2.1-((1-c^2)*w)*x.2.2,w*x.2.1+r*x.2.2)

/-- Rotation about the second oblique axis with parameters `r,w`. -/
@[expose] def turnD (c t r w : ℝ) (x : Point) : Point :=
  (r*x.1+((1-c^2)*w)*x.2.2,
   ((1-r)*t)*x.1+x.2.1-(((1-c^2)*t)*w)*x.2.2,r*x.2.2-w*x.1)

/-- First-axis generator at cosine `c` and scaled sine parameter one. -/
@[expose] def A (c t : ℝ) := turnA c t c 1
/-- Second-axis generator at the same cosine and scaled sine. -/
@[expose] def D (c t : ℝ) := turnD c t c 1

/-- Trace read from the three images of the standard basis. -/
def axialTrace (T : Point → Point) : ℝ := (T e).1+(T f).2.1+(T j).2.2

theorem unitA (c t r w : ℝ) (h : r^2+(1-c^2)*w^2=1) (x y : Point) :
    form c t (turnA c t r w x) (turnA c t r w y) = form c t x y := by
  calc
    _ = form c t x y + (r^2+(1-c^2)*w^2-1)*(1-t^2)*
          (x.2.1*y.2.1+(1-c^2)*x.2.2*y.2.2) := by
      simp only [form,turnA]
      ring
    _ = _ := by rw [h]; ring

theorem unitD (c t r w : ℝ) (h : r^2+(1-c^2)*w^2=1) (x y : Point) :
    form c t (turnD c t r w x) (turnD c t r w y) = form c t x y := by
  calc
    _ = form c t x y + (r^2+(1-c^2)*w^2-1)*(1-t^2)*
          (x.1*y.1+(1-c^2)*x.2.2*y.2.2) := by
      simp only [form,turnD]
      ring
    _ = _ := by rw [h]; ring

theorem orientA (c t r w : ℝ) (h : r^2+(1-c^2)*w^2=1) (x y z : Point) :
    volume (turnA c t r w x) (turnA c t r w y) (turnA c t r w z) = volume x y z := by
  calc
    _ = (r^2+(1-c^2)*w^2)*volume x y z := by simp only [volume,turnA]; ring
    _ = _ := by rw [h,one_mul]

theorem orientD (c t r w : ℝ) (h : r^2+(1-c^2)*w^2=1) (x y z : Point) :
    volume (turnD c t r w x) (turnD c t r w y) (turnD c t r w z) = volume x y z := by
  calc
    _ = (r^2+(1-c^2)*w^2)*volume x y z := by simp only [volume,turnD]; ring
    _ = _ := by rw [h,one_mul]

theorem first_quadrature :
    let w := Real.sqrt 115 / 8
    let x := turnA (-2/3) (-1/5) (-1/24) w f
    (-1/24 : ℝ)^2 + (1-(-2/3 : ℝ)^2)*w^2 = 1 ∧
    x = (-5/24,-1/24,w) ∧
    form (-2/3) (-1/5) f x = 0 ∧ form (-2/3) (-1/5) x x = 1 := by
  let w := Real.sqrt 115 / 8
  have h : (-1/24 : ℝ)^2 + (1-(-2/3 : ℝ)^2)*w^2 = 1 := by
    have hw : w^2 = 115/64 := by
      unfold w
      rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 115)]
      norm_num
    rw [hw]
    norm_num
  refine ⟨h,?_,?_,?_⟩
  · norm_num [turnA,f]
  · norm_num [form,turnA,f]
  · exact (unitA (-2/3) (-1/5) (-1/24) w h f f).trans (by norm_num [form,f])

theorem fixed_axes (c t r w : ℝ) :
    turnA c t r w e = e ∧ turnD c t r w f = f := by
  simp [turnA,turnD,e,f]

theorem quarter_fourth (t : ℝ) (x : Point) :
    A 0 t (A 0 t (A 0 t (A 0 t x))) = x ∧ D 0 t (D 0 t (D 0 t (D 0 t x))) = x := by
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_),Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
    simp only [A,D,turnA,turnD] <;> ring

/-- The vector with all three oblique coordinates equal to one. -/
@[expose] def pole : Point := (1,1,1)

theorem product_axis (t : ℝ) :
    A 0 t (D 0 t pole) = pole ∧ axialTrace (A 0 t ∘ D 0 t) = t^2-2*t ∧
    A 0 t (A 0 t pole) = (1+2*t,-1,-1) ∧
    form 0 t pole (A 0 t (A 0 t pole)) = (3*t-1)*(t+1) := by
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_),?_,Prod.ext ?_ (Prod.ext ?_ ?_),?_⟩ <;>
    simp only [axialTrace,Function.comp_apply,A,D,turnA,turnD,pole,e,f,j,form] <;> ring

theorem second_quadrature :
    A 0 (1/3) (D 0 (1/3) pole) = pole ∧
    axialTrace (A 0 (1/3) ∘ D 0 (1/3)) - 1 = -14/9 ∧
    form 0 (1/3) pole pole = 32/9 ∧
    A 0 (1/3) (A 0 (1/3) pole) = (5/3,-1,-1) ∧
    form 0 (1/3) pole (A 0 (1/3) (A 0 (1/3) pole)) = 0 := by
  obtain ⟨p,h,b,w⟩ := product_axis (1/3)
  exact ⟨p,by rw [h]; norm_num,by norm_num [form,pole],
    by rw [b]; norm_num,by rw [w]; norm_num⟩

end Butson.EightMoment.Rotation.Circles
