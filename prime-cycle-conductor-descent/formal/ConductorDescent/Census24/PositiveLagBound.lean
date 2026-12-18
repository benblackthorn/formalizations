module

public import ConductorDescent.Census24.PositiveOrthogonal
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A one-row inequality for complementary pairs

Each row contributes a nonnegative energy. The two energies
add to fifty times the squared norm of the test vector. Pairing
with another translate and applying Cauchy gives the bound.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

variable {F G : Frame 5 4} {w : Plane → ℤ}

/-- Regard one row of counts as an integer vector on the product group. -/
@[expose]
def row (F : Frame 5 4) (p : Plane) : ℤ := F p.1 p.2

private theorem row_auto (F : Frame 5 4) (j : ZMod 4) (d : Digit 5) :
    auto (row F) (j,d) = edge F j d := by
  unfold auto
  rw [← Equiv.sum_comp (Equiv.subRight (j,d))]
  have he (p : Plane) : Equiv.subRight (j,d) p = p-(j,d) := rfl
  simp only [he, sub_add_cancel, Fintype.sum_prod_type, row, Prod.fst_sub, Prod.snd_sub,
    edge, Nat.cast_sum, Nat.cast_mul]

private theorem total (h : Linked F G) (hw : Balanced w) :
    ∑ t, (auto (row F) t + auto (row G) t) * auto w t = 50 * auto w 0 := by
  have he (j : ZMod 4) (d : Digit 5) :
      (auto (row F) (j,d) + auto (row G) (j,d)) * auto w (j,d) =
        (charge F j d + charge G j d)*auto w (j,d) +
          50*(mark j : ℤ)*mark d*auto w (j,d) := by
    rw [row_auto, row_auto, charge, charge]
    rw [← add_mul]
    congr 1
    unfold mark
    split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero] <;> omega
  rw [Fintype.sum_prod_type]
  simp only [he, sum_add_distrib]
  rw [residual h hw.auto, zero_add, sum_eq_single 0]
  · rw [sum_eq_single 0]
    · simp only [mark, ite_true, Nat.cast_one, mul_one]
      rfl
    · intro d _ hd
      simp [mark, hd]
    simp
  · intro j _ hj
    simp [mark, hj]
  simp

theorem lag_bound (h : Linked F G) (hw : Balanced w) (k : Plane) :
    (∑ t, row F t * auto w (t+k)) ^ 2 ≤ 50 * (auto w 0)^2 :=
  scan_bound _ _ _ k (total h hw)

end ConductorDescent.Pentagon.Positive
