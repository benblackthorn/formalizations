module

public import ConductorDescent.Interval.Small.Nine.Signs
public import ConductorDescent.Interval.Small.Nine.Masks
public import ConductorDescent.Interval.Small.Nine.Words

/-!
# Two disjointness tests for the signed rows
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

/-- Opposite scores always address the same cell. Either both must
pass the next test, or one of the two signs is wrong. -/
@[expose]
def accept (label : ℕ → ℕ) (u z : ℕ) (next : Bool) : Bool :=
  let c := label (if u < z then z-u else u-z)
  if c == 0 then next else if c == 1 then z < u else u < z

/-- A new high-digit origin cyclically permutes the three scores. -/
@[expose]
def center (v : ℕ) (p : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  median (dot v p.1) (dot v p.2.1) (dot v p.2.2.1)

/-- Check the sign of the combined score, allowing deferral only for list 16. -/
@[expose]
def liftTest (n u v : ℕ) (p : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let e := center v p + 1123 * digit 0 + u
  accept label3 (e * p.2.2.2) (11260 * 1073741824 * p.2.2.2) (n == 16)

/-- Check the sign for one quotient partition and test all lifts if the sign is deferred. -/
@[expose]
def quotientTest (n v : ℕ) (p : ℕ × List ℕ) : Bool :=
  let u := dot v p.1 + 3 * digit 0
  accept label1 u (30 * 1073741824)
    (shifts.all (liftTest n u (matrix fun j => word n (atSite p.2 j))))

/-- Run the quotient test on all 560 partitions of the chosen word. -/
@[expose]
def checkWord (n : ℕ) : Bool := masks.all (quotientTest n (matrix (word n)))

/-- Test n consecutive words beginning at index i. -/
@[expose]
def testBlock (i n : ℕ) : Bool := (List.range' i n).all checkWord

end ConductorDescent.Interval.Small.NineSites
