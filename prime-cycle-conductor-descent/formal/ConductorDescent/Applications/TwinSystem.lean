module

public import ConductorDescent.Applications.SoloRoster

/-!
# Linear equations on a common pair of five-sets

The common masks have union l. The two outer masks have
simple sites s and double sites d. Their difference takes
the two signs on s and vanishes elsewhere. Test each such
choice in parallel, with the ten signs on l left unknown.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

/-- Expand each incidence of a subset to a field of width w. -/
@[expose]
def spread (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, k, i =>
    spread w n k i ||| ((if k = 0 then 0
      else if i = n then DigitCheck.mask (w * Solo.weightCard n (k - 1))
      else spread w n (k - 1) i) <<< (w * Solo.weightCard n k))

/-- Assign the positive sign to half the simple sites, rounded down. -/
@[expose]
def choices (w k : ℕ) (s : ℕ → ℕ) (i : ℕ) : Lanes :=
  let n := Solo.weightCard k (k / 2)
  OddCatalog.small (fun j =>
    let nz := repeatBits w n (s j)
    let good := Plane.anyBit (fun u =>
      repeatBits w n (OddCatalog.walk 30 s (fun _ => 1) j u) &&&
      spread w k (k / 2) u) k
    ⟨nz, 0, nz ^^^ good⟩) i

/-- Push a new field on the low side, keeping the first ten fields. -/
@[expose]
def beginAt (w : ℕ) (a b : ℕ) : ℕ :=
  (a &&& DigitCheck.mask w) ||| ((b &&& DigitCheck.mask (w * 9)) <<< w)

/-- Push three planes at once. -/
@[expose]
def push (w : ℕ) (u v : Lanes) : Lanes :=
  ⟨beginAt w u.nz v.nz, beginAt w u.two v.two, beginAt w u.neg v.neg⟩

/-- Read only selected columns, packing them in reverse order. -/
@[expose]
def squeeze (w : ℕ) (l : ℕ → ℕ) (f : ℕ → Lanes) : ℕ → Lanes
  | 0 => blank
  | i + 1 =>
    let v := squeeze w l f i
    select (l i) (push w (f i) v) v

/-- One coefficient of the autocorrelation. -/
@[expose]
def energy (x : ℕ → Lanes) (t : ℕ) : Lanes :=
  total (fun i => times (x i) (x ((i + t) % 29))) 29

/-- Append the affine term above the ten unknown coefficients. -/
@[expose]
def extraField (w : ℕ) (v b : Lanes) : Lanes :=
  ⟨v.nz ||| (b.nz <<< (w * 10)), v.two ||| (b.two <<< (w * 10)),
    v.neg ||| (b.neg <<< (w * 10))⟩

/-- At lag t+1 evaluate the linear equation on the ten selected sites. -/
@[expose]
def traceRow (w k : ℕ) (l s d : ℕ → ℕ) (t : ℕ) : Lanes :=
  let m := Solo.weightCard k (k / 2)
  let q := w * m
  let v := choices w k s
  let f := fun i => plus (v ((i + t + 1) % 29)) (v ((29 + i - (t + 1)) % 29))
  let x := squeeze q (fun i => repeatBits w (m * 10) (l i)) f 29
  let a := fun i => (⟨l i ||| s i ||| d i, d i, 0⟩ : Lanes)
  let b := plus (plus (energy a (t + 1)) (energy (fun i => mark (l i)) (t + 1)))
    ⟨DigitCheck.mask w, DigitCheck.mask w, 0⟩
  extraField q x (plus (broadcast w m b) (energy v (t + 1)))

end ConductorDescent.Twin
