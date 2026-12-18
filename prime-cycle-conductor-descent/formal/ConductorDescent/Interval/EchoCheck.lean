module

public import ConductorDescent.Interval.EchoKeys
public import ConductorDescent.Interval.EchoSpec

/-!
# Recovering the common grade and the marks

At a given sum each pair from grade two can be tested
against a short list in grade five. A nonzero coefficient
in the equation at difference three gives the common
grade-one entry.
-/

public section

namespace ConductorDescent.Interval.Echo

universe u v

open Finset Digits Triad Moment

/-- Recover both marked first moments and compare two exact colour counts. -/
@[expose]
noncomputable def mismatch (l : Lists) (x m r s u v z : K) : Bool :=
  let a := m - z
  let b := a - bar m
  !present (index l.a) a || !present (index l.b) b ||
    decide (tr b ≠ z) || decide (count 1 a b x r s u v ≠ count 5 a b x r s u v)

/-- Solve for the trace using the second equation, treating zero sum separately. -/
@[expose]
noncomputable def checkTrace (l : Lists) (q : K) (x r s u v : Data) : Bool :=
  let m := (x.2 - (r.1-s.1) * bar x.1) * x.1⁻¹
  let req := cost r s u v - r.1 * m - reflect u.1 * bar m
  let fail := mismatch l x.1 m r.1 s.1 u.1 v.1
  if q = 0 then decide (req ≠ 0) || (traces l.b).all fail else fail (req * q⁻¹)

/-- Solve the equation at difference three to obtain the grade-one data. -/
@[expose]
noncomputable def checkPair (l : Lists) (q : K) (r s u v : Data) : Bool :=
  let d := reflect (u.1-v.1)
  let t := u.1 * bar r.1 + v.1 * bar s.1
  if d = 0 then decide (t ≠ 0) else
  let x := -t * d⁻¹
  !present (index l.x) x || checkTrace l q (x,lookup (index l.x) x) r s u v

/-- Check every candidate sharing the same normalized sum. -/
@[expose]
noncomputable def excluded (l : Lists) (q : K) : Bool :=
  let a := pairs (decide (q = 0)) (index l.r) (index l.s) q
  let b := pairs false (index l.u) (index l.v) (reflect q)
  a.all fun k => b.all fun j => checkPair l q k.1 k.2 j.1 j.2

end ConductorDescent.Interval.Echo
