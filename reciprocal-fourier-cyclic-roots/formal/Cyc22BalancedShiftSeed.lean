module

public import Cyc22CapWave

/-!
# The same row supports and signed equations as integer cyclic shifts
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Row support, long and short column labels, and short-channel sign.
We only use differences on N; the value of sign at the common row is zero. -/
structure Cut where
  /-- Allowed row support of the cyclic table. -/
  S : Finset F
  /-- Directions for the long-column equations. -/
  L : Finset F
  /-- Directions for the short-column difference equations. -/
  N : Finset F
  /-- Integer weight on the rows of the cyclic cut. -/
  sign : F → ℤ

/-- Integer table with both coordinates in the residue field. -/
abbrev Tab := F → F → ℤ

/-- Weighted sum along an affine line of the integer table. -/
@[expose] def takeAt (w : F → ℤ) (h : Tab) (d i : F) : ℤ :=
  ∑ x : F, w x * h x (i-d*x)

/-- Zero table rows outside the prescribed support set. -/
abbrev Supported (c : Cut) (h : Tab) : Prop :=
  ∀ x ∉ c.S, ∀ i, h x i = 0

/-- Equality of signed line sums for all short directions at each offset. -/
abbrev ShortEq (c : Cut) (h : Tab) : Prop :=
  ∀ d ∈ c.N, ∀ e ∈ c.N, ∀ i, takeAt c.sign h d i = takeAt c.sign h e i

/-- All equalities here are in the integers, including the zero mean. -/
structure Seed (c : Cut) (f : Tab) : Prop where
  support : Supported c f
  mean : ∀ x, ∑ i, f x i = 0
  long : ∀ d ∈ c.L, ∀ i, takeAt 1 f d i = 0
  short : ShortEq c f

/-- No zero-mean condition after the last successful antidifference.
The same constant works across the long set, not just for each d separately. -/
structure Lift (c : Cut) (h : Tab) : Prop where
  support : Supported c h
  long : ∃ b : ℤ, ∀ d ∈ c.L, ∀ i, takeAt 1 h d i = b
  short : ShortEq c h
  mass : ∃ x, ((∑ i, h x i : ℤ) : F) ≠ 0

/-- Modulated sum of a signal with integer weights. -/
@[expose] noncomputable def readAt (q : C22ProjectiveRoot) (w : F → ℤ)
    (a : F → ℂ) (d : F) : ℂ :=
  ∑ x : F, (w x : ℂ) * (capWave q (d*x) * a x)

/-- Input before integralization. The same complex signal a occurs
in both equations, not a second signal with the same zero count. -/
structure Physical (q : C22ProjectiveRoot) (c : Cut) (a : F → ℂ) : Prop where
  support : ∀ x ∉ c.S, a x = 0
  some : ∃ x, a x ≠ 0
  long : ∀ d ∈ c.L, readAt q 1 a d = 0
  short : ∀ d ∈ c.N, ∀ e ∈ c.N, readAt q c.sign a d = readAt q c.sign a e

theorem take_scale {f g : Tab} {b : ℤ} (he : ∀ x i, f x i = b * g x i)
    (w : F → ℤ) (d i : F) : takeAt w f d i = b * takeAt w g d i := by
  rw [takeAt, takeAt, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [he]
  ring

theorem Seed.cancel {c : Cut} {f g : Tab} (hf : Seed c f) {b : ℤ} (hb : b ≠ 0)
    (he : ∀ x i, f x i = b * g x i) : Seed c g := by
  constructor
  · intro x hx i
    apply mul_left_cancel₀ hb
    rw [← he, hf.support x hx i, mul_zero]
  · intro x
    apply mul_left_cancel₀ hb
    rw [Finset.mul_sum, mul_zero]
    simpa only [he] using hf.mean x
  · intro d hd i
    apply mul_left_cancel₀ hb
    rw [← take_scale he, hf.long d hd i, mul_zero]
  · intro d hd e he' i
    apply mul_left_cancel₀ hb
    rw [← take_scale he, ← take_scale he, hf.short d hd e he' i]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
