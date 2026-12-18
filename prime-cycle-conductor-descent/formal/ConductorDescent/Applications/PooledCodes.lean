module

public import ConductorDescent.Applications.PooledCatalog
public import ConductorDescent.Applications.PlaneSieve

/-!
# Checking coverage of the representatives

A support among the twelve positive residues has a twelve-bit
code. The bit set of all codes of weight at most five is built
one position at a time. Removing the supports contained in the
multiples of five leaves exactly the unit translates in the catalog.
-/

public section

namespace ConductorDescent.Pooled

/-- Positive half of the nonzero units. -/
@[expose]
def units : List ℕ := [1, 2, 3, 4, 6, 7, 8, 9, 11, 12]

/-- Absolute value after multiplying a residue by m. -/
@[expose]
def scale (m i : ℕ) : ℕ := min (m * i % 25) (25 - m * i % 25)

/-- Code of a subset of the first n positive integers. -/
@[expose]
def code (x : List ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => code x n + if n + 1 ∈ x then 2 ^ n else 0

/-- Codes with at most k set bits among the first n. -/
@[expose]
def sparse : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => sparse n k ||| if k = 0 then 0 else sparse n (k - 1) <<< 2 ^ n

/-- Every unit dilation of a catalog entry. -/
@[expose]
def seen : ℕ :=
  Plane.unionList (fun x => Plane.unionList (fun m => 2 ^ code (x.map (scale m)) 12)
    units) catalog

/-- The four subsets of the two positive nonunits. -/
@[expose]
def omitted : List (List ℕ) := [[], [5], [10], [5, 10]]

theorem coverage : sparse 12 5 =
    seen ||| Plane.unionList (fun x => 2 ^ code x 12) omitted := by
  decide +kernel

theorem regular : catalog.all (fun x =>
    decide (x.Nodup ∧ x.length ≤ 5) && x.all fun i => decide (0 < i ∧ i ≤ 12)) = true := by
  decide +kernel

end ConductorDescent.Pooled
