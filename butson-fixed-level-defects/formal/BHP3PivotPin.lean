module

public import BHP3PivotFree

public section

/- Substitute the negative complementary row divided by a nonzero
pivot. The inverse of that same pivot is mapped from the base field. -/
namespace BHP3Rect.Pivot

variable {I K L : Type} [DecidableEq I] [Field K] [Field L]

/-- Solve one constraint for the pivot using the other free coordinates. -/
@[expose] noncomputable def pin (σ : K →+* L) (s : Finset I)
    (p : I) (a : I → K) (x : I → L) (j : I) : L :=
  if j = p then -(σ ((a p)⁻¹) * ∑ k ∈ s.erase p, σ (a k) * x k) else x j

variable (σ : K →+* L) {s : Finset I} {p : I} {a : I → K}

omit [DecidableEq I] in
theorem pivot_unit (ha : a p ≠ 0) :
    σ (a p) * σ ((a p)⁻¹) = 1 ∧ σ (a p) ≠ 0 := by
  have h : σ (a p) * σ ((a p)⁻¹) = 1 := by
    rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  exact ⟨h,fun he => zero_ne_one (by rw [he,zero_mul] at h; exact h)⟩

theorem unaffected (a : I → K) (x : I → L) (i : I) (hi : i ∈ s.erase p) :
    pin σ s p a x i = x i := ite_eq_right (Finset.mem_erase.mp hi).1

theorem pin_zero (hp : p ∈ s) (ha : a p ≠ 0) (x : I → L) :
    (∑ j ∈ s, σ (a j) * pin σ s p a x j) = 0 := by
  have ht : (∑ j ∈ s.erase p, σ (a j) * pin σ s p a x j) =
      ∑ j ∈ s.erase p, σ (a j) * x j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [unaffected σ a x j hj]
  rw [← Finset.add_sum_erase s _ hp,ht,pin,ite_eq_left rfl,
    mul_neg,← mul_assoc,(pivot_unit σ ha).1,one_mul,neg_add_cancel]

theorem pin_fixed (hp : p ∈ s) (ha : a p ≠ 0) {x : I → L}
    (hz : (∑ j ∈ s, σ (a j) * x j) = 0) : pin σ s p a x = x := by
  have h := pin_zero σ hp ha x
  have ht : (∑ j ∈ s.erase p, σ (a j) * pin σ s p a x j) =
      ∑ j ∈ s.erase p, σ (a j) * x j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [unaffected σ a x j hj]
  rw [← Finset.add_sum_erase s _ hp,ht] at h
  rw [← Finset.add_sum_erase s _ hp] at hz
  funext j
  by_cases he : j = p
  · subst j
    exact mul_left_cancel₀ (pivot_unit σ ha).2 (add_right_cancel (h.trans hz.symm))
  · exact ite_eq_right he

end BHP3Rect.Pivot
