module

public import ConductorDescent.Census24.PositiveLagBound
public import ConductorDescent.Census24.PositiveDirections

/-!
# An integral test vector

The four columns are a pair of integer vectors followed by
their negatives. The vectors satisfy exact zero sums in each
digit class.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

/-- The four successive values at a given digit. -/
@[expose]
def quadrature (x y : ℤ) (j : ZMod 4) :=
  if j = 0 then x else if j = 1 then y else if j = 2 then -x else -y

/-- The first column of the test vector. -/
@[expose]
def cosine : List ℤ :=
  [8,8,7,6,4,2,0,-2,-3,-5,-6,-7,-8,-8,-7,-6,-5,-3,-2,0,2,4,6,7,8]

/-- The second column of the test vector. -/
@[expose]
def sine : List ℤ :=
  [0,2,4,6,7,8,8,8,7,6,5,3,1,-1,-3,-5,-6,-7,-8,-8,-8,-7,-6,-4,-2]

/-- The basic integral test vector on the product group. -/
@[expose]
def wave (p : Plane) :=
  quadrature (cosine.getD p.2.val 0) (sine.getD p.2.val 0) p.1

theorem sum_digits (f : Digit 5 → ℤ) :
    ∑ d, f d = ((List.range 25).map fun i : ℕ => f i).sum := by
  rw [Grid.cyclic_sum, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

private theorem checked_classes : ∀ (j : ZMod 4) (d : Digit 5),
    ((List.range 25).map fun i : ℕ => wave (j,d+5*i)).sum = 0 := by
  decide +kernel

theorem wave_balanced : Balanced wave := by
  constructor
  · intro i d
    rw [← Equiv.sum_comp (Equiv.subRight i)]
    have h (j : ZMod 4) : i + Equiv.subRight i j = j := add_sub_cancel _ _
    simp only [h]
    rw [Grid.cyclic_sum]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    let u := cosine.getD d.val 0
    let v := sine.getD d.val 0
    change u + v + -u + -v = 0
    omega
  intro j d
  rw [sum_digits]
  exact checked_classes j d

end ConductorDescent.Pentagon.Positive
