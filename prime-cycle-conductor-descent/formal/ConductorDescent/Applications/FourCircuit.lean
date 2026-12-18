module

public import ConductorDescent.Applications.FourNorm

/-!
# The two convolution checks

The first product must be constant outside zero, hence on any
word its action is scalar multiplication up to a constant. The
other product must violate the corresponding formula for
an indicator vanishing on the two outer masks.
-/

public section

namespace ConductorDescent.FourBlocks

open DigitCheck Triples

/-- Sum of the two outer masks. -/
@[expose]
def outer (a t : ℕ) : Lanes := plus (mark (slice a 1 t)) (mark (slice a 2 t))

/-- The inhomogeneous term modulo constants. -/
@[expose]
def target (a t : ℕ) : Lanes := convolution (outer a) (autoc a 1) t

/-- The two products with the proposed multiplier. -/
@[expose]
def action (a t : ℕ) : Lanes := convolution (multiplier a) (operator a) t

/-- Action of the multiplier on the inhomogeneous term. -/
@[expose]
def result (a t : ℕ) : Lanes := convolution (multiplier a) (target a) t

/-- Positions where the first product differs from the required action. -/
@[expose]
def irregular (a : ℕ) : ℕ :=
  DigitCheck.mask span &&& Plane.anyBit (fun j =>
    (diff (action a j) (plus (action a 1) (if j = 0 then scale a else blank))).nz) 29

/-- An outer site cannot belong to the inner mask. -/
@[expose]
def forbidden (a t : ℕ) : ℕ := slice a 1 t ||| slice a 2 t

/-- Use the result at the last outer site as a reference value. -/
@[expose]
def reference (a : ℕ) : ℕ → Lanes
  | 0 => blank
  | j + 1 => select (forbidden a j) (result a j) (reference a j)

/-- Record a different value, either at another outer site or by
an amount different from the proposed scalar. -/
@[expose]
def separates (a t : ℕ) : ℕ :=
  let d := diff (result a t) (reference a 29)
  d.nz &&& (forbidden a t ||| (diff d (scale a)).nz)

/-- Each row must have a site that separates it. -/
@[expose]
def witnesses (a : ℕ) : ℕ := DigitCheck.mask span &&& Plane.anyBit (separates a) 29

end ConductorDescent.FourBlocks
