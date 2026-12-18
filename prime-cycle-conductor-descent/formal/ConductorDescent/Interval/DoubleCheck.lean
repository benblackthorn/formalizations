module

public import ConductorDescent.Interval.DoubleSpec
public import ConductorDescent.Interval.ThirdStrip
public import ConductorDescent.Interval.MomentCandidates

/-!
# Solving for the two marked positions

Two candidate first moments in grade five force the first
moments of grades one and two on the second row. At each
possible marked trace the equation at grade two then
determines both marked first moments.
-/

public section

namespace ConductorDescent.Interval.Double

universe u v

open Finset Digits Triad Moment

/-- Check one value of the marked trace against the remaining equation. -/
@[expose]
noncomputable def marks (a b : ℕ) (u v t : Data) (x l : K) : Bool :=
  let m := (cost u v t - t.1 * l) * (reflect u.1)⁻¹
  let e := bar m - l
  let f := e - m
  !present a e || !present b f || decide (tr (lookup a e + lookup b f) ≠
    norm e + norm f + norm u.1 + norm v.1 + norm t.1 + norm x + norm x)

/-- Check all marked traces after solving for the remaining first moments. -/
@[expose]
noncomputable def fails (a b x s : ℕ) (ls : List K) (u v : Data) : Bool :=
  let t := reflect (u.1 + v.1)
  let d := reflect (v.1 - u.1)
  let q := v.1 * bar t
  !present s t ||
    if d = 0 then decide (q ≠ 0) else
    let r := -q * d⁻¹
    !present x r || (decide (reflect u.1 ≠ 0) &&
      ls.all (marks a b u v (t,lookup s t) r))

/-- Solve with normalized grade-five data and verified lookup tables. -/
@[expose]
noncomputable def empty (as bs us vs ts xs : List Data) : Bool :=
  let a := index as
  let b := index bs
  let v := index vs
  let t := index ts
  let x := index xs
  let ls := traces bs
  certified a as && certified b bs && covers v vs && covers t ts && covers x xs &&
  (reps us).all fun p => (readout v).all fun q => fails a b x t ls p q

/-- Apply the test to the displayed populations. -/
@[expose]
noncomputable def test (s t : Third.Row) : Bool :=
  empty (choices true s.1) (choices true t.1) (choices false s.2.2.2)
    (choices false t.2.2.2) (choices false t.2.2.1) (choices false t.2.1)

end ConductorDescent.Interval.Double
