module

public import ConductorDescent.Interval.EchoCheck

/-!
# Checking the normalized sums in intervals

Partition the list of possible sums for a profile. Each
partial check is evaluated by the kernel independently.
-/

public section

namespace ConductorDescent.Interval.Echo

universe u v

open Finset Digits Triad Moment

/-- Both lookup coverage and exclusion at every normalized sum. -/
@[expose]
noncomputable def test (p : Third.Row × Third.Row) : Bool :=
  let l := lists p.1 p.2
  ready l && totals.all (excluded l)

theorem done {p : Third.Row × Third.Row}
    (a : ready (lists p.1 p.2) = true)
    (b : totals.all (excluded (lists p.1 p.2)) = true) : test p = true :=
  Bool.and_eq_true_iff.mpr ⟨a,b⟩

theorem combine {f : K → Bool} {i n : ℕ}
    (a : ((totals.drop i).take n).all f = true)
    (b : (totals.drop (i+n)).all f = true) :
    (totals.drop i).all f = true := by
  rw [← List.drop_drop] at b
  rw [← List.take_append_drop n (totals.drop i), List.all_append, a, b, Bool.true_and]

end ConductorDescent.Interval.Echo
