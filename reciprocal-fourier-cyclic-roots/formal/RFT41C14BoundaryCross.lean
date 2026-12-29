module

public import RFT41C14BoundaryReflect

public section

/- The two short equations and one inverse relation suffice. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

theorem forbidden_cross (hq : IsPrimitiveRoot q 14) (Z : Layer) (m : K)
    (size : Z.card = 3) (c : (∑ t ∈ Z,(t-m)) = 0) (i j p r : K)
    (ne : i ≠ j) (pr : p ≠ r) (x y u v : ℂ)
    (r₁ : test q Z m (i-p)*x + test q Z m (i-r)*y = 0)
    (r₂ : test q Z m (j-p)*x + test q Z m (j-r)*y = 0)
    (c₁ : test q Z m (i-p)*u + test q Z m (j-p)*v = 0) :
    x + y = 0 ∨ u + v = 0 := by
  by_cases z : x+y = 0
  · exact Or.inl z
  let a := test q Z m (i-p)
  let b := test q Z m (i-r)
  let l := test q Z m (j-p)
  let d := test q Z m (j-r)
  have det : a*d-b*l = 0 := by
    have e : (a*d-b*l)*(x+y) = 0 := by
      calc
        _ = (d-l)*(a*x+b*y) + (a-b)*(l*x+d*y) := by ring
        _ = 0 := by unfold a b l d; rw [r₁,r₂]; ring
    exact (mul_eq_zero.mp e).resolve_right z
  have pair := test_square hq Z m size c
  have mir := ((pair (i-p) (j-r)).sub (pair (i-r) (j-p))).mirror hq det
  have second := short_moment hq Z m size c i j p r ne pr det
  have h := reflect hq Z m size c second
  rw [h (i-p),h (j-r),h (i-r),h (j-p)] at mir
  have good := test_nz hq Z m size (i-p)
  have row : a*x + b*y = 0 := r₁
  have col : a*u + l*v = 0 := c₁
  rcases adjacent det mir with eq|eq
  · rw [← eq,← mul_add] at row
    exact Or.inl ((mul_eq_zero.mp row).resolve_left good)
  · rw [← eq,← mul_add] at col
    exact Or.inr ((mul_eq_zero.mp col).resolve_left good)

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
