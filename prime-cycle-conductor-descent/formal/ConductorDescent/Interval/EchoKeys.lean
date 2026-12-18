module

public import ConductorDescent.Interval.WheelCheck
public import ConductorDescent.Interval.MomentCandidates

/-!
# Pairing candidate first moments by their sum

Normalize the common sum of the two grade-two entries.
When it is zero, normalize the first entry separately.
For each sum its reflected value controls the two
grade-five entries.
-/

public section

namespace ConductorDescent.Interval.Echo

universe u v

open Finset Digits Triad Moment

/-- All seven lists before matching the two grade pairs. -/
structure Lists where
  /-- Mark in the first row. -/
  a : List Data
  /-- Mark in the second row. -/
  b : List Data
  /-- Matched grade-one moments. -/
  x : List Data
  /-- Grade two in the first row. -/
  r : List Data
  /-- Grade two in the second row. -/
  s : List Data
  /-- Grade five in the first row. -/
  u : List Data
  /-- Grade five in the second row. -/
  v : List Data

/-- Read the seven lists from a projected profile. -/
@[expose]
def lists (x y : Third.Row) : Lists :=
  ⟨choices true x.1, choices true y.1, Wheel.coupled x.2.1 y.2.1,
    choices false x.2.2.1, choices false y.2.2.1,
    choices false x.2.2.2, choices false y.2.2.2⟩

/-- Checks on the seven lookup tables, including the nonzero grade-one first moment. -/
@[expose]
def ready (l : Lists) : Bool :=
  certified (index l.a) l.a && certified (index l.b) l.b &&
  covers (index l.x) l.x && covers (index l.r) l.r && covers (index l.s) l.s &&
  covers (index l.u) l.u && covers (index l.v) l.v && !(present (index l.x) 0)

/-- Orbit sector for the logarithm, allowing zero as a separate case. -/
@[expose]
def small (x : K) : Bool := decide (x.val < 104 ∨ x = 0)

/-- The possible sums in the first sector. -/
@[expose]
def totals := keys.filter small

/-- Match all pairs of a given sum using the second table. -/
@[expose]
def pairs (thin : Bool) (x y : ℕ) (q : K) : List (Data × Data) :=
  (readout x).filterMap fun a =>
    let b := q - a.1
    if (!thin || small a.1) && present y b then some (a,b,lookup y b) else none

theorem match_mem {x y : ℕ} {a b : Data} {q : K} {thin : Bool}
    (l : Includes x a) (r : Includes y b) (sum : a.1 + b.1 = q)
    (h : thin = true → small a.1 = true) : (a,b) ∈ pairs thin x y q := by
  refine List.mem_filterMap.mpr ⟨a,readout_mem l,?_⟩
  have e : (!thin || small a.1) = true := by cases thin <;> simp_all
  simp only [← sum, add_sub_cancel_left, e, r.1, r.2, Prod.mk.eta, Bool.true_and, ite_true]

end ConductorDescent.Interval.Echo
