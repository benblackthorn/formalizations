module

public import Cyc22PaleyFiveConstraint

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Two small scalar checks over F11, not mask or rank enumerations. -/
theorem five_row_table : ∀ i j : F, i ≠ 0 → j ≠ 0 → 1 ≠ i → 1 ≠ j → i ≠ j →
    8*(i+j+i*j) ≠ 3*(1+i+j)^2 := by decide

theorem five_column_table : ∀ i j : F, i ≠ 0 → j ≠ 0 → 1 ≠ i → 1 ≠ j → i ≠ j →
    3*(i+j) ≠ 2 → 3*(i+j) ≠ 4 → i^2+4*i*j+j^2-3*(i+j)+2 ≠ 0 := by decide

theorem five_scale {a b c : F} (ha : ReverseAxes a b c) :
    ReverseAxes 1 (a⁻¹*b) (a⁻¹*c) := by
  rw [← inv_mul_cancel₀ ha.nz₁]
  have hn := inv_ne_zero ha.nz₁
  exact ⟨mul_ne_zero hn ha.nz₁,mul_ne_zero hn ha.nz₂,mul_ne_zero hn ha.nz₃,
    fun h => ha.ab (mul_left_cancel₀ hn h),fun h => ha.ac (mul_left_cancel₀ hn h),
    fun h => ha.bc (mul_left_cancel₀ hn h)⟩

theorem five_row_exclusion {l a b c : F} (ha : ReverseAxes a b c)
    (hc : a+b+c = 4*l) (he : threeE a b c = 6*l^2) : False := by
  have g := five_scale ha
  apply five_row_table _ _ g.nz₂ g.nz₃ g.ab g.ac g.bc
  rw [← inv_mul_cancel₀ ha.nz₁]
  calc
    _ = (a⁻¹)^2 * (8 * threeE a b c) := by
      unfold threeE
      linear_combination -(8*a⁻¹*(b+c)) * (inv_mul_cancel₀ ha.nz₁)
    _ = (a⁻¹)^2 * (3 * (a+b+c)^2) := by rw [he,hc]; ring
    _ = _ := by ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
