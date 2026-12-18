module

public import ConductorDescent.Applications.DigitMatrix

/-!
# Quadratic forms on the free coordinates

Use a square array of coefficients in row order. Broadcasting
the two vectors along different axes gives their outer product.
This is a direct way to restrict a squared difference to the
linear parametrization.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Tile a coefficient vector horizontally. -/
@[expose]
def across (w d : ℕ) (x : Lanes) : Lanes := broadcast (w * d) d x

/-- Tile a coefficient vector vertically. -/
@[expose]
def down (w d : ℕ) (x : Lanes) : Lanes :=
  collect (w * d) (fun i => broadcast w d (get w i x)) d

/-- Evaluate an array of coefficients, keeping both copies of an off-diagonal term. -/
@[expose]
def form (w p d : ℕ) (v : Lanes) (y : Word) : ZMod 5 :=
  ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d, coeff w p (i * d + j) v * y i * y j

variable {w p d i j : ℕ} {x x' z : Lanes}

theorem field_bound (hp : p < w) (hj : j < d) : j * w + p < w * d := by
  have h := Nat.mul_le_mul_right w hj
  rw [Nat.succ_mul, Nat.mul_comm d w] at h
  omega

theorem grid (w p d i j : ℕ) (v : Lanes) :
    coeff w p (i * d + j) v = coeff (w * d) (j * w + p) i v := by
  rw [coeff, coeff, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm d w, Nat.add_assoc]

theorem across_coeff (hp : p < w) (hi : i < d) (hj : j < d) (v : Lanes) :
    coeff w p (i * d + j) (across w d v) = coeff w p j v := by
  rw [grid, across, coeff_broadcast (field_bound hp hj) hi]
  rfl

theorem down_coeff (hp : p < w) (hi : i < d) (hj : j < d) (v : Lanes) :
    coeff w p (i * d + j) (down w d v) = coeff w p i v := by
  rw [grid, down, coeff_collect (field_bound hp hj) hi]
  have he := coeff_broadcast hp hj (get w i v)
  rw [coeff, at_get] at he
  exact he

theorem form_outer (y : Word)
    (ha : ∀ i < d, ∀ j < d, coeff w p (i * d + j) x = coeff w p j z)
    (hb : ∀ i < d, ∀ j < d, coeff w p (i * d + j) x' = coeff w p i z) :
    form w p d (times x x') y = score w p d z y ^ 2 := by
  rw [pow_two, score, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h₁ := ha i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  have h₂ := hb i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  unfold coeff at *
  rw [at_times, h₁, h₂]
  ac_rfl

end ConductorDescent.DigitCheck
