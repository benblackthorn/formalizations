module

public import ConductorDescent.Applications.PentagonLayout
public import ConductorDescent.Applications.PentagonWindow

/-!
# Four product scores at each resolution

For the new time character opposite time columns have opposite
coefficients. Hence only the parent array and the first half of
the child are needed. Append the four products to the earlier
scores, with fifty minus the product in the opposite history.
-/

public section

namespace ConductorDescent.Pentagon.Grid

open Binary


namespace Stage

variable (s : Stage)

/-- For a < n, read a or the representative of its negative modulo n. -/
@[expose]
def exponent (n a : ℕ) (rev : Bool) := if rev then (n-a)%n else a

/-- An alphabet character and a time character on a parent cell. -/
@[expose]
def coefficient (h : ℕ) (rev : Bool) (i : ℕ) :=
  let j := i/s.alphabet
  let d := i%s.alphabet
  (s.time ^ exponent (2*s.k) j rev *
    s.letter ^ ((h+1)*exponent s.alphabet d rev)) % s.p

/-- Linear evaluation of an array of k time columns. -/
@[expose]
def linear (x h : ℕ) (rev : Bool) :=
  total (fun i => cell x i * s.coefficient h rev i) s.cells % s.p

/-- First half minus second half at one frequency. -/
@[expose]
def factor (x h : ℕ) (rev : Bool) :=
  (s.p - s.linear (s.source x) h rev + 2*s.linear x h rev) % s.p

/-- The product at the h-th sampled character. -/
@[expose]
def score (x h : ℕ) :=
  (s.factor x h false * s.factor x h true) % s.p

/-- Forward or opposite version of the product. -/
@[expose]
def entry (x : ℕ) (back : Bool) (h : ℕ) :=
  if back then (s.p+50-s.score x h)%s.p else s.score x h

/-- Width of the new comparison key. -/
@[expose]
def keyBits := 4*s.places + s.past

/-- Earlier comparison key stored with the parent. -/
@[expose]
def previous (x : ℕ) (back : Bool) :=
  piece (s.source x) (if back then s.span+s.past else s.span) s.past

/-- The new product scores occupy the low places. -/
@[expose]
def key (x : ℕ) (back : Bool) :=
  pack s.places (s.entry x back) 4 + 2^(4*s.places) * s.previous x back

/-- The activity indicator is inherited. -/
@[expose]
def active (x : ℕ) := piece (s.source x) (s.span+s.past+s.past) 1

/-- Output record for a retained child. -/
@[expose]
def emit (x : ℕ) :=
  record (s.span+s.span) s.keyBits (s.next x) (s.key x false) (s.key x true) (s.active x)

/-- Comparison on the entire stage. -/
@[expose]
def test : Scan.Test where
  admits := s.Admits
  left x := s.key x false
  right x := s.key x true
  zone x := min (s.key x false) (s.key x true)
  active x := s.active x = 1
  emit := s.emit

end Stage

end ConductorDescent.Pentagon.Grid
