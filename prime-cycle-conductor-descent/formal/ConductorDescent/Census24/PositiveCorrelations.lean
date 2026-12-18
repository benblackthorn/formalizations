module

public import ConductorDescent.Census24.PositiveWave

/-!
# Exact autocorrelation of the test vector

After subtracting 1610, the two tables give half the
autocorrelation at time zero and time one.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

/-- Coefficients with the storage offset removed. -/
@[expose]
def centered (l : List ℕ) (d : Digit 5) : ℤ := l.getD d.val 0 - (1610 : ℤ)

private theorem checked_table : ∀ (j : ZMod 4) (d : Digit 5),
    ((List.range 4).map fun i : ℕ => ((List.range 25).map fun e : ℕ =>
      wave (((i : ZMod 4), (e : Digit 5))+(j,d)) * wave (i,e)).sum).sum =
        2 * quadrature (centered real d) (centered imag d) j := by
  decide +kernel

theorem wave_auto (j : ZMod 4) (d : Digit 5) :
    auto wave (j,d) = 2 * quadrature (centered real d) (centered imag d) j := by
  rw [auto, Fintype.sum_prod_type, Grid.cyclic_sum]
  simp_rw [sum_digits]
  have h := checked_table j d
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at h
  exact h

theorem wave_at_zero : auto wave 0 = 3220 := by
  rw [show (0 : Plane) = (0,0) from rfl, wave_auto]
  decide

end ConductorDescent.Pentagon.Positive
