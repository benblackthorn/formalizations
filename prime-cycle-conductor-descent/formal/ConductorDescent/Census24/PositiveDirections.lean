module

public import ConductorDescent.Census24.PositiveFrame

/-!
# Forty integer tests for a quarter refinement

The two coefficient lists are real and imaginary correlation
coefficients shifted by 1610. At each of ten frequencies we
use four translates of the test vector.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

/-- Coefficients for the first parity column. -/
@[expose]
def real : List ℕ :=
  [3220,3167,3018,2780,2469,2105,1710,1309,925,586,310,118,18,
   18,118,310,586,925,1309,1710,2105,2469,2780,3018,3167]

/-- Coefficients for the other parity column. -/
@[expose]
def imag : List ℕ :=
  [1610,2010,2386,2710,2966,3136,3212,3186,3062,2846,2552,2200,1810,
   1410,1020,668,374,158,34,8,84,254,510,834,1210]

/-- The ten frequencies with four translates per frequency. -/
@[expose]
def directions : List (ℕ × ℕ) :=
  [0,6,3,9].flatMap fun h => [1,2,3,4,6,7,8,9,11,12].map fun c => (c,h)

/-- Store twenty-five coefficients in twelve-bit fields. -/
@[expose]
def weights (l : List ℕ) (z : ℕ × ℕ) :=
  Binary.pack 12 (fun i => l.getD ((z.1*i+z.2)%25) 0) 25

/-- Propose both coefficient lists at each of the specified directions. -/
def proposals (ds : List (ℕ × ℕ)) (r s : List ℕ) := ds.map fun z =>
  let make := fun l : List ℕ => (List.range 25).foldl (fun n i =>
    n + (l.getD ((z.1*i+z.2)%25) 0 <<< (12*i))) 0
  (make r,make s)

/-- The forty pairs of coefficient lists. -/
@[expose]
noncomputable def tables : List (ℕ × ℕ) :=
  eval% ((delta% proposals) (delta% directions) (delta% real) (delta% imag))

theorem tables_eq : tables = directions.map (fun z => (weights real z,weights imag z)) := by
  exact Eq.trans (b := proposals directions real imag) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Positive
