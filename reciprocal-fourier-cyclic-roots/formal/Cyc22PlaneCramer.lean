module

public import Cyc22PlaneBrackets

/-! Necessity of each integer bracket equation for a nonzero complex relation. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

theorem annihilated_bracket {r s t : ℂ} (hn : ¬ (r = 0 ∧ s = 0 ∧ t = 0))
    {x y z : Point} (hx : linearAt r s t x = 0) (hy : linearAt r s t y = 0)
    (hz : linearAt r s t z = 0) : bracket x y z = 0 := by
  have drop (coord : Point → ℤ) :
      linearAt r s t x * (coord (exterior y z) : ℂ) +
        linearAt r s t y * (coord (exterior z x) : ℂ) +
        linearAt r s t z * (coord (exterior x y) : ℂ) = 0 := by
    rw [hx, hy, hz]
    ring
  have e₁ : r * (bracket x y z : ℂ) = 0 := by
    refine Eq.trans ?_ (drop Point.first)
    simp only [linearAt, bracket, scalar, exterior, Int.cast_mul, Int.cast_add, Int.cast_sub]
    ring
  have e₂ : s * (bracket x y z : ℂ) = 0 := by
    refine Eq.trans ?_ (drop Point.second)
    simp only [linearAt, bracket, scalar, exterior, Int.cast_mul, Int.cast_add, Int.cast_sub]
    ring
  have e₃ : t * (bracket x y z : ℂ) = 0 := by
    refine Eq.trans ?_ (drop Point.third)
    simp only [linearAt, bracket, scalar, exterior, Int.cast_mul, Int.cast_add, Int.cast_sub]
    ring
  by_contra h
  have nz : (bracket x y z : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h
  exact hn ⟨(mul_eq_zero.mp e₁).resolve_right nz, (mul_eq_zero.mp e₂).resolve_right nz,
    (mul_eq_zero.mp e₃).resolve_right nz⟩

/-- Four maximal affine brackets based at one point. -/
abbrev FlatFour (a b c d : Point) : Prop :=
  bracket a b c = 0 ∧ bracket a b d = 0 ∧ bracket a c d = 0 ∧ bracket b c d = 0

/-- Complex homogeneous dependence on four differences. -/
abbrev KillsFour (a b c d : Point) : Prop :=
  ∃ r s t : ℂ, ¬ (r = 0 ∧ s = 0 ∧ t = 0) ∧
    linearAt r s t a = 0 ∧ linearAt r s t b = 0 ∧
    linearAt r s t c = 0 ∧ linearAt r s t d = 0

theorem flat_of_kills {a b c d : Point} (h : KillsFour a b c d) : FlatFour a b c d := by
  obtain ⟨r, s, t, hn, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨annihilated_bracket hn h₁ h₂ h₃, annihilated_bracket hn h₁ h₂ h₄,
    annihilated_bracket hn h₁ h₃ h₄, annihilated_bracket hn h₂ h₃ h₄⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
