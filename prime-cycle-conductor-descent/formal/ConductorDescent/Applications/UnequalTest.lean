module

public import ConductorDescent.Applications.UnequalRows

/-!
# Rejection in a window of affine systems

If the last coordinate is free, check a bound on the
number of free entries and try all sign assignments.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

/-- Simultaneous reconstruction of all assignments. -/
@[expose]
def recover (w n d : ℕ) (M : ℕ → Lanes) (i : ℕ) : Lanes :=
  total (fun j => times (broadcast w (2 ^ d) (get w j (basis w n 30 d M i)))
    (Refinement.signs w d j)) d

/-- Failure of at least one sign condition. -/
@[expose]
def bad (w n d : ℕ) (M : ℕ → Lanes) : ℕ :=
  let v := recover w n d M
  Plane.anyBit (fun i => ((v i).nz ^^^ DigitCheck.mask (w * 2 ^ d)) ||| (v i).two) n

/-- Elimination and the sign test, including the affine coordinate. -/
@[expose]
def solved (w n d : ℕ) (M : ℕ → Lanes) : Bool :=
  let P := pivot w (n + 1) 30 M
  let r := hit w P n
  let x := Plane.anyBit (tally w P (n + 1)) (d + 1)
  (r ||| x == DigitCheck.mask w) &&
    (bad w (n + 1) d M ||| repeatBits w (2 ^ d) r == DigitCheck.mask (w * 2 ^ d))

/-- Apply the test after restoring a common mask of size k from n available sites. -/
@[expose]
def trial (a w n k r d : ℕ) : Bool :=
  let q := w * Solo.weightCard n k
  let M := system q r (base a w n k) (restore a w n k up) (restore a w n k down)
  solved q (19 + r) d M

end ConductorDescent.Unequal
