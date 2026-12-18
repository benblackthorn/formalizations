module

public import ConductorDescent.Applications.MiddleTrack
public import ConductorDescent.Applications.SoloRoster

/-!
# An augmented system for a middle level

The unknowns consist of the entries on the other parity
class followed by one. A pivot in the final column proves
inconsistency. Test every admissible cardinality of the
selected middle level.
-/

public section

namespace ConductorDescent.MiddleMasks

open Motion DigitCheck

/-- Indicator of a prescribed parity class in every lane. -/
@[expose]
def fixed (M : ℕ → Bool) (w i : ℕ) : Lanes :=
  OddCatalog.small (fun j => if M j then mark (DigitCheck.mask w) else blank) i

/-- Indicators of every subset of size r of the k selected sites. -/
@[expose]
def picked (M : ℕ → Bool) (k r i : ℕ) : Lanes :=
  OddCatalog.small (fun j => if M j then mark (Solo.chooseMask k r (Solo.count M j)) else blank) i

/-- Coefficient of the other middle level. -/
@[expose]
def linear (w : ℕ) (m p : Track) : Track :=
  let t := add (mul w p (rev m)) (mul w m (rev p))
  let h := sub (mul w p (rev p)) t
  mul w h (rev p)

/-- Constant term of the linear condition. -/
@[expose]
def offset (w : ℕ) (m p : Track) : Track :=
  let t := add (mul w p (rev m)) (mul w m (rev p))
  let c := mul w p (rev p)
  let h := sub c t
  add (mul w h t) (mul w (mul w m (rev m)) c)

/-- Compare consecutive coefficients of the residual word. -/
@[expose]
def row (M : ℕ → Bool) (k r t : ℕ) : Lanes :=
  let w := Solo.weightCard k r
  let s := 29 - k
  let m := fixed M w
  let p := picked M k r
  let l := linear w m p
  let c := offset w m p
  collect w (fun j => if j = s then diff (c t) (c (t + 1))
    else
      let i := Solo.pos (Solo.other M) j 29
      diff (l ((29 + t - i) % 29)) (l ((29 + (t + 1) - i) % 29))) (s + 1)

/-- Inconsistency for every subset. -/
@[expose]
def check (M : ℕ → Bool) (k r : ℕ) : Bool :=
  let s := 29 - k
  let w := Solo.weightCard k r
  hit w (pivot w (s + 1) 28 (row M k r)) s == DigitCheck.mask w

/-- Two complementary possible sizes of the selected middle level. -/
@[expose]
def accept (n : ℕ) (r : Bool) : Bool :=
  let M := Solo.column n r (Solo.useOdd n r)
  let k := Solo.count M 29
  decide (k ≤ 10 ∨ k = 15) && (decide (k ≤ 5) ||
    (check M k 5 && (decide (k = 10) || check M k (k - 5))))

/-- Every side of every mask in the specified interval passed. -/
@[expose]
def Span (a l : ℕ) : Prop := ∀ n, a ≤ n → n < a + l → ∀ b, accept n b = true

variable {a l k : ℕ}

theorem single (h : accept a false = true) (g : accept a true = true) :
    Span a 1 := by
  intro n hn hn' b
  obtain rfl : n = a := by omega
  cases b
  · exact h
  exact g

theorem Span.append (h : Span a l) (g : Span (a + l) k) : Span a (l + k) := by
  intro i hi hi'
  rcases lt_or_ge i (a + l) with he | he
  · exact h i hi he
  exact g i he (by omega)

end ConductorDescent.MiddleMasks
