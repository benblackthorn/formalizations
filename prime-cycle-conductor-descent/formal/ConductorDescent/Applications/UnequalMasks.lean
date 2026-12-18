module

public import ConductorDescent.Applications.UnequalChecks

/-!
# Restoring the common intersection

For each signed support the common mask may occupy any
required number of sites outside the anchor and both signs.
Read those sites in increasing order.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

/-- A window in one of the three columns of sets. -/
@[expose]
def cut (a w : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  OddCatalog.small (fun j => (f j >>> a) &&& DigitCheck.mask w) i

/-- Sites available for the common part. -/
@[expose]
def freeSites (a w i : ℕ) : ℕ := OddCatalog.small (fun j =>
  DigitCheck.mask w ^^^ (cut a w anchor j ||| cut a w up j ||| cut a w down j)) i

/-- Restored common sites across all choices. -/
@[expose]
def common (a w n k i : ℕ) : ℕ := OddCatalog.small (fun j =>
  let x := freeSites a w
  let h := Solo.weightCard n k
  let selected := Plane.anyBit (fun u =>
    repeatBits w h (OddCatalog.walk 30 x (fun _ => 1) j u) &&& Twin.spread w n k u) n
  repeatBits w h (x j) &&& selected) i

/-- Repeat the anchor once per restoration. -/
@[expose]
def base (a w n k i : ℕ) : ℕ :=
  OddCatalog.small (fun j => repeatBits w (Solo.weightCard n k) (cut a w anchor j)) i

/-- Adjoin the common positions to one support. -/
@[expose]
def restore (a w n k : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  OddCatalog.small (fun j =>
    repeatBits w (Solo.weightCard n k) (cut a w f j) ||| common a w n k j) i

end ConductorDescent.Unequal
