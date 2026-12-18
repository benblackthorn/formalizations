module

public import ConductorDescent.Interval.EchoTrace

/-!
# An exact comparison at grade difference zero

Read the contribution of a singleton grade to the
column at time difference one. The unmarked contribution
is unchanged by a common shift in its colours.
-/

public section

namespace ConductorDescent.Interval.Echo

universe u v

open Finset Digits Triad Moment

/-- Same-grade pairs at a fixed colour difference above the time step one. -/
@[expose]
noncomputable def hits (mark : Bool) (d : Fin 7) (x : K) : ℕ :=
  Digits.total fun c =>
    if ¬(mark ∧ (c = 0 ∨ c = d)) ∧ gap c (c-d) x = 1 then 1 else 0

/-- Contributions from all four grades of one row. -/
@[expose]
noncomputable def row (d : Fin 7) (a x r u : K) : ℕ :=
  hits true d a + hits false d x + hits false d r + hits false d u

/-- The combined exact count at one colour difference. -/
@[expose]
noncomputable def count (d : Fin 7) (a b x r s u v : K) : ℕ :=
  row d a x r u + row d b (-x) s v

theorem hits_shift (d : Fin 7) (x : K) (i : Fin 7) :
    hits false d (chi i * x) = hits false d x := by
  simp only [hits, Digits.total_eq, Bool.false_eq_true, false_and, not_false_eq_true,
    true_and, gap_shift]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.subRight i)]
  simp only [Equiv.subRight_apply, sub_right_comm _ d i]

theorem count_shift (d : Fin 7) (a b x r s u v : K) (i j k : Fin 7) :
    count d a b (chi i * x) (chi j * r) (chi j * s) (chi k * u) (chi k * v) =
      count d a b x r s u v := by
  simp only [count, row, ← mul_neg, hits_shift]

end ConductorDescent.Interval.Echo
