module

public import ConductorDescent.Applications.TripleRecord
public import ConductorDescent.Applications.DigitReduce

/-!
# The circulant multipliers

Compute one simultaneous multiplier for each record in a window.
Take the product of the six other Frobenius conjugates of the
operator. One more factor gives a norm on each packet. The
dilation by two exchanges packets, so the product of those norms
is scalar away from the trivial character. If the scalar is zero
use the exchanged norm as an annihilator.

The subsequent checks multiply out the answer in every window.
They do not require the success of this construction.
-/

public section

namespace ConductorDescent.FourBlocks

open DigitCheck Triples

/-- Number of records in each window. -/
@[expose]
def span : ℕ := 31980

/-- A single column restricted to a window starting at a. -/
@[expose]
def slice (a k t : ℕ) : ℕ :=
  OddCatalog.small (fun i => (picked k i >>> a) &&& DigitCheck.mask span) t

/-- Convolve two columns of functions of time. -/
@[expose]
def convolution (x y : ℕ → Lanes) (t : ℕ) : Lanes :=
  OddCatalog.small (fun d =>
    total (fun i => times (x i) (y ((d + 29 - i) % 29))) 29) t

/-- Autocorrelation of an outer mask. -/
@[expose]
def autoc (a k t : ℕ) : Lanes :=
  convolution (fun i => mark (slice a k i)) (fun j => mark (slice a k ((29 - j) % 29))) t

/-- Difference of outer autocorrelations. -/
@[expose]
def operator (a t : ℕ) : Lanes :=
  OddCatalog.small (fun i => diff (autoc a 2 i) (autoc a 1 i)) t

/-- Dilation on the time axis. -/
@[expose]
def rotate (u : ℕ) (f : ℕ → Lanes) (t : ℕ) : Lanes := f ((u * t) % 29)

/-- The first three conjugates. -/
@[expose]
def first (a : ℕ) : ℕ → Lanes :=
  convolution (convolution (rotate 5 (operator a)) (rotate 25 (operator a)))
    (rotate 9 (operator a))

/-- The six conjugates other than the original. -/
@[expose]
def rest (a : ℕ) : ℕ → Lanes := convolution (first a) (rotate 9 (first a))

/-- The full product with the packets exchanged. -/
@[expose]
def exchanged (a : ℕ) : ℕ → Lanes :=
  rotate 2 (convolution (operator a) (rest a))

/-- The regular case. -/
@[expose]
def regular (a : ℕ) : ℕ → Lanes := convolution (rest a) (exchanged a)

/-- Candidate for the scalar part. -/
@[expose]
def scale (a : ℕ) : Lanes :=
  let l := convolution (operator a) (regular a)
  diff (l 0) (l 1)

/-- Use a different product in singular cases. -/
@[expose]
def multiplier (a t : ℕ) : Lanes := OddCatalog.small (fun i =>
  select (scale a).nz (regular a i) (exchanged a i)) t

end ConductorDescent.FourBlocks
