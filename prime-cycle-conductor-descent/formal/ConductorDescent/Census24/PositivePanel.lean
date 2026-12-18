module

public import ConductorDescent.Census24.PositivePatterns
public import ConductorDescent.Census24.PositiveDirections

/-!
# Reading all pairs of choices at once

The two sides of an additive test have periods 462 and 463.
The final position on the second side is padding. Every actual
pair therefore appears once in a run of 213906 positions.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

/-- The weight and the slots with positive contribution. -/
@[expose]
def contribution (w : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let u := (w >>> (12*p.1)) &&& 4095
  let h := if u > 1610 then u-1610 else 1610-u
  let a := if u > 1610 then p.2 else units 462 - p.2
  (h*a,h)

/-- Add 32768 to each signed score. -/
@[expose]
noncomputable def signed (l : List ℕ) (w : ℕ) :=
  let ps := (l.zip patterns).map (contribution w)
  2*(ps.map Prod.fst).sum + (32768-(ps.map Prod.snd).sum)*units 462

/-- Take absolute values in parallel using bit fifteen of each field. -/
@[expose]
def magnitude (x : ℕ) :=
  let m := ((x &&& (32768*units 462)) >>> 15)*32767
  (x &&& m) ||| ((65536*units 462-x) &&& (32767*units 462-m))

/-- The top bit of a field is set exactly when the sum exceeds 11384. -/
@[expose]
noncomputable def fails (xs ys : List ℕ) (p : ℕ × ℕ) :=
  let a := tile (17*462) (magnitude (signed xs p.1)) 9 463
  let b := tile (17*463) (magnitude (signed ys p.2)) 9 462
  (a+b+54151*units 213906) &&& (65536*units 213906)

/-- When adjacent letters coincide, select later occurrences first. -/
@[expose]
noncomputable def duplicates (l : List ℕ) : ℕ :=
  (List.range 11).foldr (fun i bad =>
    if l.getD i 0 == l.getD (i+1) 0 then
      (patterns.getD i 0 &&& (units 462-patterns.getD (i+1) 0)) ||| bad
    else bad) 0

/-- The surviving positions at spacing seventeen. -/
@[expose]
noncomputable def allowed (x : ℕ) : ℕ :=
  let xs := letters x 0
  let ys := letters x 1
  let a := tile (17*462) (duplicates xs) 9 463
  let b := tile (17*463) (duplicates ys ||| (1 <<< (17*462))) 9 462
  let fs := tables.foldr (fun p bad => fails xs ys p ||| bad) 0
  let bad := a ||| b ||| (fs >>> 16)
  units 213906 ^^^ (units 213906 &&& bad)

/-- The two mask choices survive the duplicate and positivity tests. -/
@[expose]
noncomputable def admissible (x a b : ℕ) : Bool :=
  (allowed x).testBit (17*address a b)

end ConductorDescent.Pentagon.Positive
