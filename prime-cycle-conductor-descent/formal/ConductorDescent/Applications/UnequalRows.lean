module

public import ConductorDescent.Applications.UnequalMasks

/-!
# The affine test with the two outer masks unknown

Use one sign per available site and one final coordinate
for the constant. The nineteen right sites precede the left
sites. Both groups are read in reverse order.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

/-- Indicators of the sites outside a union. -/
@[expose]
def outside (w : ℕ) (A X : ℕ → ℕ) (i : ℕ) :=
  OddCatalog.small (fun j => DigitCheck.mask w ^^^ (A j ||| X j)) i

/-- Pack the selected fields with the last one at the low end. -/
@[expose]
def packSites (w n : ℕ) (s x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let h := packSites w n s x i
    DigitCheck.choose (repeatBits w n (s i)) ((h <<< w) ||| (x i &&& DigitCheck.mask w)) h

/-- The two groups of fields followed by the affine coordinate. -/
@[expose]
def concatenate (w n : ℕ) (f g x y : ℕ → ℕ) (b : ℕ) :=
  (packSites w 19 f x 29 &&& DigitCheck.mask (w * 19)) |||
    ((packSites w n g y 29 &&& DigitCheck.mask (w * n)) <<< (w * 19)) |||
    (b <<< (w * (19 + n)))

/-- Relative shift in one of the two directions. -/
@[expose]
def moved (x : ℕ → ℕ) (t i : ℕ) : ℕ := x ((i + t) % 29)

/-- Nonzero part of the signed coefficient. -/
@[expose]
def factor (x y : ℕ → ℕ) (t i : ℕ) :=
  moved x (29 - t) i ^^^ moved y t i

/-- Negate the sum of twice the anchor norm and the two other norms. -/
@[expose]
def rhs (A X Z : ℕ → ℕ) (t : ℕ) : Lanes :=
  let a := Twin.energy (fun i => mark (A i)) t
  let x := Twin.energy (fun i => mark (X i)) t
  let z := Twin.energy (fun i => mark (Z i)) t
  minus (plus (plus (plus a a) x) z)

/-- The directed equation at a nonzero lag. -/
@[expose]
def lag (w n : ℕ) (A X Z : ℕ → ℕ) (t : ℕ) : Lanes :=
  let f := outside w A Z
  let g := outside w A X
  let b := rhs A X Z t
  ⟨concatenate w n f g (factor Z A t) (factor A X t) b.nz, b.two <<< (w * (19 + n)),
    concatenate w n f g (moved A t) (moved X t) b.neg⟩

/-- Add the two equations for the total masses. -/
@[expose]
def system (w n : ℕ) (A X Z : ℕ → ℕ) (i : ℕ) : Lanes :=
  if i < 28 then lag w n A X Z (i + 1)
  else if i = 28 then mark (DigitCheck.mask (w * (n + 1)) <<< (w * 19))
  else
    let b := DigitCheck.mask w <<< (w * (19 + n))
    ⟨DigitCheck.mask (w * 19) ||| b, 0, b⟩

end ConductorDescent.Unequal
