module

public import ConductorDescent.Interval.CrossSpec
public import ConductorDescent.Interval.WheelCheck
public import ConductorDescent.Interval.MomentCandidates

/-!
# A test using the first marked trace

Given the grade-one pair, the grade-two entry and
the trace of the first mark, solve for grade three.
The equation in difference one then gives the second
mark. Test its trace against the last equation.
-/

public section

namespace ConductorDescent.Interval.Cross

universe u v

open Finset Digits Triad Moment

/-- Recover the first moment at grade three. -/
@[expose]
noncomputable def solve (x r u : Data) (s : K) : K :=
  (r.1 * s - sumPair r u) * (bar x.1)⁻¹

/-- Recover the second marked coordinate. -/
@[expose]
noncomputable def other (x r : Data) (t v s : K) : K :=
  -((x.2 - r.1 * bar x.1 - v * bar t) * x.1⁻¹) - s

/-- Fail grade or mark membership or violate the equation in difference three. -/
@[expose]
noncomputable def fails (b t v : ℕ) (x r u : Data) (s : K) : Bool :=
  let k := solve x r u s
  let l := reflect k
  let z := other x r k l s
  !present t k || !present v l || !present b z ||
    decide (lookup t k + reflect (lookup v l) ≠
      k * tr z + r.1 * x.1 + u.1 * bar r.1 - l * bar x.1)

/-- Verify the second mark’s table and the four shifted grade tables,
then test each possible first marked trace. -/
@[expose]
noncomputable def empty (as bs xs rs us ts vs : List Data) : Bool :=
  let b := index bs
  let r := index rs
  let u := index us
  let t := index ts
  let v := index vs
  certified b bs && covers r rs && covers u us && covers t ts && covers v vs &&
    (reps xs).all fun x => decide (x.1 ≠ 0 ∧ bar x.1 ≠ 0) &&
      (readout r).all fun q =>
        let p := reflect q.1
        !present u p || (traces as).all (fails b t v x q (p,lookup u p))

/-- Apply the trace calculation to the three singleton grades of each row. -/
@[expose]
noncomputable def test (x y : Third.Row) : Bool :=
  empty (choices true x.1) (choices true y.1) (Wheel.coupled x.2.1 y.2.1)
    (choices false x.2.2.1) (choices false x.2.2.2)
    (choices false y.2.2.1) (choices false y.2.2.2)

end ConductorDescent.Interval.Cross
