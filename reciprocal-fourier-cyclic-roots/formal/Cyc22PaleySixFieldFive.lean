module

public import Cyc22PaleySixFieldMix

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- A tuple retains the physical order, even before distinguishing its labels. -/
structure Five where
  /-- First field coordinate of the ordered five-site record. -/
  a : F
  /-- Second field coordinate of the ordered five-site record. -/
  b : F
  /-- Third field coordinate of the ordered five-site record. -/
  c : F
  /-- Fourth field coordinate of the ordered five-site record. -/
  d : F
  /-- Fifth field coordinate of the ordered five-site record. -/
  e : F

namespace Five

variable (r : Five)

/-- Apply the same residue transformation to all five entries. -/
@[expose] def map (f : F → F) : Five := ⟨f r.a, f r.b, f r.c, f r.d, f r.e⟩

/-- Unordered set of the five recorded field entries. -/
@[expose] def keys : Keys := {r.a,r.b,r.c,r.d,r.e}

/-- Power sum of the five entries with repetitions retained. -/
@[expose] def power (n : ℕ) : F := r.a^n+r.b^n+r.c^n+r.d^n+r.e^n

/-- List of sums over 1-element subsets of the five positions. -/
@[expose] def one : List F := [r.a,r.b,r.c,r.d,r.e]

/-- List of sums over 2-element subsets of the five positions. -/
@[expose] def two : List F :=
  [r.a+r.b, r.a+r.c, r.a+r.d, r.a+r.e, r.b+r.c,
   r.b+r.d, r.b+r.e, r.c+r.d, r.c+r.e, r.d+r.e]

/-- List of sums over 3-element subsets of the five positions. -/
@[expose] def three : List F :=
  [r.a+r.b+r.c, r.a+r.b+r.d, r.a+r.b+r.e, r.a+r.c+r.d, r.a+r.c+r.e,
   r.a+r.d+r.e, r.b+r.c+r.d, r.b+r.c+r.e, r.b+r.d+r.e, r.c+r.d+r.e]

/-- List of sums over 4-element subsets of the five positions. -/
@[expose] def four : List F :=
  [r.a+r.b+r.c+r.d, r.a+r.b+r.c+r.e, r.a+r.b+r.d+r.e,
   r.a+r.c+r.d+r.e, r.b+r.c+r.d+r.e]

/-- List of sums over 5-element subsets of the five positions. -/
@[expose] def five : List F := [r.a+r.b+r.c+r.d+r.e]

/-- Combined list of singleton, pair and full sums. -/
@[expose] def rising : List F := r.one ++ r.two ++ r.five

/-- Zero followed by all triple and four-position sums. -/
@[expose] def falling : List F := [0] ++ r.three ++ r.four

/-- Elimination without division by the pair sum. -/
@[expose] def major : List F :=
  mix r.five r.two ++ mix r.three r.three ++ mix r.two r.two ++ r.three

/-- Combined list of mixed subset sums for the minor term. -/
@[expose] def minor : List F :=
  mix r.five r.three ++ mix r.four r.three ++ mix r.four r.two ++
    mix r.three r.one ++ mix r.two r.one ++ r.two

theorem pair_size : r.rising.length = r.falling.length := by rfl

theorem joint_size : r.major.length = r.minor.length := by
  simp only [major,minor,List.length_append,mix_length]; rfl

end Five

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
