module

public import Mathlib.Data.Nat.Notation

/-!
# The 718 exponent lists on eight sites
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

/-- The punctured triangle is followed by two freely rotated triangles. -/
@[expose]
def negative (a b i : ℕ) : ℕ :=
  if i < 2 then (i+1)*35 else if i < 5 then a+(i-2)*35 else b+(i-5)*35

/-- A singleton and a heptagon. -/
@[expose]
def seven (a i : ℕ) : ℕ := if i < 1 then 0 else a+(i-1)*15

/-- Two pentagons, punctured at the nontrivial cube roots. -/
@[expose]
def five (i : ℕ) : ℕ :=
  ((if i < 4 then 35 else 70) + (i%4+1)*21) % 105

/-- Two base triangles are given in the direction of the shorter distance
modulo 35. Nonbase blocks may share a coset or occupy separate cosets. -/
@[expose]
def word (n : ℕ) : ℕ → ℕ :=
  if n < 630 then negative (n%35) ((n%35 + n/35)%35)
  else if n < 665 then negative (n-630) 105
  else if n < 700 then negative 105 (105+(n-665))
  else if n = 700 then negative 105 210
  else if n < 716 then seven (n-701)
  else if n = 716 then seven 105
  else five

end ConductorDescent.Interval.Small.EightSites
