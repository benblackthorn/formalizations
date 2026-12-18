module

public import ConductorDescent.Further.Doubling
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Solving the doubling equations

First propagate all offsets with initial value zero. Subtract their
contributions to the two final equations. The adjugate then gives initial
values solving the whole system after scaling by the determinant.
-/

public section

namespace ConductorDescent.Further.Doubling

variable {d n : ℕ} {e : Fin n ≃ Index d} {short : Bool}

/-- Propagate a prescribed sequence of differences with initial value zero. -/
private def offset (y : Index d → ℤ) (b : Bool) : ℕ → ℤ
  | 0 => 0
  | j + 1 => 2 * offset y b j + if hj : j < d then y (.inr (b, ⟨j, hj⟩)) else 0

private theorem solve (short : Bool) (y : Index d → ℤ) :
    ∃ u, ∀ i, output short u i = determinant d short * y i := by
  let s := offset y
  let f := y (.inl false) - s false d + s true d
  let g := y (.inl true) - (if short then 0 else s false d) - s true d
  let m := (2 : ℤ) ^ d
  let t := if short then (1 : ℤ) else m - 1
  let start (b : Bool) := if b then m * g - t * f else m * f + (m - 1) * g
  let u (b : Bool) (j : ℕ) := 2 ^ j * start b + determinant d short * s b j
  have first (b) : u b 0 = start b := by simp [u, s, offset]
  have last (b) : u b d = m * start b + determinant d short * s b d := rfl
  have det : (determinant d short : ℤ) = m ^ 2 + (m - 1) * t := determinant_int d short
  refine ⟨u, ?_⟩
  rintro (b | ⟨b, j⟩)
  · cases b <;> cases short <;>
      simp only [output, last, first, det, start, f, g, t, Bool.false_eq_true, ↓reduceIte] <;> ring
  have step : s b (j.val + 1) = 2 * s b j.val + y (.inr (b, j)) := by
    simp only [s, offset, dite_eq_left j.isLt]
  simp only [output, u, step, pow_succ]
  ring

/-- All right sides become integral images after multiplication by the determinant. -/
theorem scaled_image (y : Fin n → ℤ) :
    InComparisonImage (matrix short e) (fun i => determinant d short * y i) := by
  exact (image_iff _).mpr (solve short (y ∘ e.symm))

/-- With zero differences the values are actual powers of two times the first. -/
private theorem chain (u : Bool → ℕ → ℤ) (b : Bool)
    (step : ∀ j : Fin d, u b (j.val + 1) - 2 * u b j.val = 0) :
    u b d = 2 ^ d * u b 0 := by
  suffices h : ∀ j ≤ d, u b j = 2 ^ j * u b 0 from h d le_rfl
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro le
    have eq := step ⟨j, le⟩
    change u b (j + 1) - 2 * u b j = 0 at eq
    rw [sub_eq_zero.mp eq, ih (by omega), pow_succ]
    ring

/-- The right side (1, -1) in the last two equations has first
coordinate 1 over the determinant, in lowest terms. -/
private def primitive : Index d → ℤ
  | .inl false => 1
  | .inl true => -1
  | .inr _ => 0

/-- Any multiplier killing the torsion must be a multiple of the determinant. -/
theorem determinant_dvd {r : ℕ} (pos : 0 < determinant d short)
    (kill : KillsComparisonTorsion (matrix short e) r) :
    (determinant d short : ℤ) ∣ (r : ℤ) := by
  obtain ⟨u, h⟩ := (image_iff _).mp
    (kill (primitive ∘ e) ⟨_, pos, scaled_image (primitive ∘ e)⟩)
  have last (b : Bool) : u b d = 2 ^ d * u b 0 := by
    apply chain
    intro j
    simpa [output, primitive] using h (.inr (b, j))
  have f := h (.inl false)
  have g := h (.inl true)
  refine ⟨u false 0, ?_⟩
  rw [determinant_int]
  cases short <;> simp [output, primitive, last] at f g ⊢ <;>
    linear_combination -(2 : ℤ) ^ d * f - (2 ^ d - 1) * g

end ConductorDescent.Further.Doubling
