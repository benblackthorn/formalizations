module

public import BHKarlssonSphere
public import BHKarlssonBlocks


public section

noncomputable section

namespace BHKarlsson

open scoped ComplexConjugate

/-- The sign of the first sphere coordinate is different in the two charts. -/
@[expose] def pole (c : Bool) := if c then -Real.sqrt 2 else Real.sqrt 2

theorem pole_sq (c : Bool) : pole c ^ 2 = 2 := by
  cases c <;> simp [pole, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Left phase of the central block at the labelled seed. -/
@[expose] def anchor (r : ℝ) : ℂ := ⟨-r/2,-r/2⟩

/-- Parameters at the origin in the two block orders. -/
@[expose] def initial (r : ℝ) : Parameters :=
  ⟨entry r 1, entry (-r) 1, 1, Complex.I, anchor r, conj (anchor r)⟩

theorem anchor_sq {r : ℝ} (h : r^2 = 2) : anchor r ^ 2 = Complex.I := by
  apply Complex.ext <;> simp [anchor, pow_two, Complex.mul_re, Complex.mul_im]
  linear_combination h / 2

theorem anchor_phase {r : ℝ} (h : r^2 = 2) : Phase (anchor r) := by
  apply Phase.of_square
  rw [anchor_sq h]
  simp [Phase]

theorem anchor_other {r : ℝ} (h : r^2 = 2) : Phase (conj (anchor r)) := by
  rw [Phase, starRingEnd_self_apply, mul_comm]
  exact anchor_phase h

theorem entry_norm {r : ℝ} (h : r^2 = 2) : ‖entry r 1‖ ^ 2 = 1 - r / 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, entry]
  linear_combination h / 4

theorem comp_norm {r : ℝ} (h : r^2 = 2) : ‖-1-entry r 1‖ ^ 2 = 1 + r / 2 := by
  rw [complement, Complex.sq_norm, Complex.normSq_apply]
  simp only [entry]
  linear_combination h / 4

private theorem den_ne {a b z : ℂ} (distinct : ‖a‖^2 ≠ ‖b‖^2) (unit : ‖z‖ = 1) :
    den a b z ≠ 0 := by
  intro e
  have h := congrArg norm (sub_eq_zero.mp e)
  exact distinct (by simpa [norm_pow, norm_mul, unit] using h.symm)

theorem unequal {r : ℝ} (h : r^2 = 2) :
    ‖entry r 1‖^2 ≠ ‖entry (-r) 1‖^2 ∧
      ‖-1-entry r 1‖^2 ≠ ‖-1-entry (-r) 1‖^2 := by
  have neg : (-r)^2 = 2 := (neg_sq r).trans h
  rw [entry_norm h, entry_norm neg, comp_norm h, comp_norm neg]
  constructor <;> intro eq <;> have z : r = 0 := by linarith
  all_goals simp [z] at h

theorem regular {r : ℝ} (h : r^2 = 2) :
    den (entry r 1) (entry (-r) 1) 1 ≠ 0 ∧
    den (-1-entry r 1) (-1-entry (-r) 1) 1 ≠ 0 ∧
    den (-1-entry r 1) (conj (-1-entry (-r) 1)) Complex.I ≠ 0 := by
  exact ⟨den_ne (unequal h).1 norm_one, den_ne (unequal h).2 norm_one,
    den_ne (by rw [Complex.norm_conj]; exact (unequal h).2) Complex.norm_I⟩

theorem move_first {r : ℝ} (h : r^2 = 2) :
    move (entry r 1) (entry (-r) 1) 1 = Complex.I := by
  apply (div_eq_iff (regular h).1).mpr
  apply Complex.ext <;> simp [den, entry, pow_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem move_second {r : ℝ} (h : r^2 = 2) :
    move (-1-entry r 1) (-1-entry (-r) 1) 1 = -Complex.I := by
  apply (div_eq_iff (regular h).2.1).mpr
  apply Complex.ext <;> simp [den, entry, pow_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem move_third {r : ℝ} (h : r^2 = 2) :
    move (-1-entry r 1) (conj (-1-entry (-r) 1)) Complex.I = -1 := by
  apply (div_eq_iff (regular h).2.2).mpr
  apply Complex.ext <;> simp [den, entry, pow_two, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [h]

end BHKarlsson
end
