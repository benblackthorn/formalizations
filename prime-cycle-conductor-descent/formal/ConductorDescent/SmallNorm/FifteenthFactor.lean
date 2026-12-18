module

public import ConductorDescent.SmallNorm.FifthPair

/-!
# The two conjugate factors of two at conductor fifteen

For primitive fifth and third roots u and w, the difference
u + u⁻¹ − w has squared modulus two. Modulo this difference
every integral sum of fifteenth roots reduces to an integral
sum of fifth roots. Thus each integral fifteenth-root sum of squared
modulus two is divisible by this difference or by its conjugate.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {w u z : ℂ}

/-- A seventh-root-free factor of two. -/
@[expose]
noncomputable def factor15 (u w : ℂ) : ℂ := u + u⁻¹ - w

theorem third_relation (hw : IsPrimitiveRoot w 3) : 1 + w + w ^ 2 = 0 := by
  have h := hw.geom_sum_eq_zero (by decide)
  rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_three] at h
  simpa using h

theorem fifth_quadratic (hu : IsPrimitiveRoot u 5) :
    (u + u⁻¹) ^ 2 + (u + u⁻¹) = 1 := by
  have nz := hu.ne_zero (by decide)
  have h := fifth_relation hu.pow_eq_one (hu.ne_one (by decide))
  field_simp
  linear_combination h

theorem factor_star (hu : IsPrimitiveRoot u 5) (hw : IsPrimitiveRoot w 3) :
    star (factor15 u w) = factor15 u (w ^ 2) := by
  have iw : w⁻¹ = w ^ 2 := by
    symm
    apply (mul_eq_one_iff_eq_inv₀ (hw.ne_zero (by decide))).mp
    rw [← pow_succ, hw.pow_eq_one]
  have iu : u⁻¹ ∈ roots 5 := (invPhase ⟨_, hu.pow_eq_one⟩).2
  rw [factor15, factor15, star_sub, star_add,
    star_eq_inv (by decide : 5 ≠ 0) hu.pow_eq_one,
    star_eq_inv (by decide : 5 ≠ 0) iu, inv_inv,
    star_eq_inv (by decide : 3 ≠ 0) hw.pow_eq_one, iw, add_comm]

theorem factor_span (hu : IsPrimitiveRoot u 5) (hw : IsPrimitiveRoot w 3) :
    factor15 u w ∈ AddSubgroup.closure (roots 15) := by
  have fifth : 5 ∣ 15 := by decide
  exact sub_mem (add_mem
    (AddSubgroup.subset_closure (letter_of_dvd fifth hu.pow_eq_one))
    (AddSubgroup.subset_closure (letter_of_dvd fifth (invPhase ⟨_, hu.pow_eq_one⟩).2)))
    (AddSubgroup.subset_closure (letter_of_dvd (by decide) hw.pow_eq_one))

theorem factor_two (hu : IsPrimitiveRoot u 5) (hw : IsPrimitiveRoot w 3) :
    factor15 u w * star (factor15 u w) = 2 := by
  rw [factor_star hu hw, factor15, factor15]
  linear_combination fifth_quadratic hu - (u + u⁻¹) * third_relation hw + hw.pow_eq_one

private theorem reduce_third (hu : IsPrimitiveRoot u 5) (hw : IsPrimitiveRoot w 3)
    (hz : z ∈ roots 3) :
    ∃ y ∈ AddSubgroup.closure (roots 5), z - y ∈ multiples 15 (factor15 u w) := by
  have h := multiple_self 15 (factor15 u w)
  have mem (x : ℂ) (hx : x ∈ roots 5) : x ∈ AddSubgroup.closure (roots 5) :=
    AddSubgroup.subset_closure hx
  have one := mem 1 (one_pow _)
  have t := add_mem (mem _ hu.pow_eq_one) (mem u⁻¹ (invPhase ⟨_, hu.pow_eq_one⟩).2)
  obtain ⟨i, hi, rfl⟩ := hw.eq_pow_of_pow_eq_one hz
  interval_cases i
  · exact ⟨_, one, by simp⟩
  · refine ⟨_, t, ?_⟩
    rw [pow_one, ← neg_sub]
    exact neg_mem h
  refine ⟨_, sub_mem (neg_mem one) t, ?_⟩
  convert h using 1
  unfold factor15
  linear_combination third_relation hw

private theorem reduce_fifteen (hu : IsPrimitiveRoot u 5) (hw : IsPrimitiveRoot w 3)
    (hz : z ∈ AddSubgroup.closure (roots 15)) :
    ∃ y ∈ AddSubgroup.closure (roots 5), z - y ∈ multiples 15 (factor15 u w) := by
  induction hz using AddSubgroup.closure_induction with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add a b _ _ l r =>
    obtain ⟨x, hx, eq⟩ := l
    obtain ⟨y, hy, ge⟩ := r
    exact ⟨_, add_mem hx hy, by rw [add_sub_add_comm]; exact add_mem eq ge⟩
  | neg a _ h =>
    obtain ⟨x, hx, eq⟩ := h
    exact ⟨_, neg_mem hx, by rw [neg_sub_neg, ← neg_sub]; exact neg_mem eq⟩
  | mem a ha =>
    have h₃ : a ^ 10 ∈ roots 3 := by
      change (a ^ 10) ^ 3 = 1
      rw [← pow_mul, show 10 * 3 = 15 * 2 from rfl, pow_mul, ha, one_pow]
    have h₅ : a ^ 6 ∈ roots 5 := by
      change (a ^ 6) ^ 5 = 1
      rw [← pow_mul, show 6 * 5 = 15 * 2 from rfl, pow_mul, ha, one_pow]
    obtain ⟨x, hx, div⟩ := reduce_third hu hw h₃
    have mem := multiple_mul div
      (AddSubgroup.subset_closure (letter_of_dvd (by decide : 5 ∣ 15) h₅))
    rw [sub_mul, ← pow_add, show 10 + 6 = 15 + 1 from rfl, pow_succ, ha, one_mul] at mem
    exact ⟨_, span_mul hx (AddSubgroup.subset_closure h₅), mem⟩

theorem fifteen_factor (hu : IsPrimitiveRoot u 5) (hw : IsPrimitiveRoot w 3)
    (hz : z ∈ AddSubgroup.closure (roots 15)) (eq : z * star z = 2) :
    z ∈ multiples 15 (factor15 u w) ∨ z ∈ multiples 15 (factor15 u (w ^ 2)) := by
  have h : (2 : ℂ) ∈ multiples 15 (factor15 u w) :=
    multiple_iff.mpr ⟨_, span_star (factor_span hu hw), factor_two hu hw⟩
  obtain ⟨x, hx, mem⟩ := reduce_fifteen hu hw hz
  rcases fifth_unit (by decide) h hu hx with hit | ⟨y, hy, inverse⟩
  · exact .inl (by simpa using add_mem mem hit)
  have div := multiple_factor (by simpa using add_mem mem hy :
    z - y ∈ multiples 15 (factor15 u w)) inverse hz (by rwa [eq])
  have final := multiple_star div
  rw [star_star, factor_star hu hw] at final
  exact .inr final

end ConductorDescent.SmallNorm
