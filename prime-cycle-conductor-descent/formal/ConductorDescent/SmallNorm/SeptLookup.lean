module

public import ConductorDescent.SmallNorm.SeptViews

/-!
# Comparing contrasts at up to three seventh roots

For a key and its complement either certify that only one
side can occur, predict complementary principal columns, or
continue to the next root. All three comparisons retain the
orientation of the first key and the same time coordinates.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Tables of proposed decisions and witnesses. -/
structure Verdict where
  /-- Decision from the first contrast and its complement. -/
  first : FilterTable
  /-- Decision from two contrasts on disjoint edge sets. -/
  second : FilterTable
  /-- Final decision from three contrasts on pairwise disjoint edge sets. -/
  third : FilterTable
  /-- Proposed principal columns in the orientation of the smaller first key. -/
  predict : FilterTable
  /-- Choice of a sparse test, an edge to omit or a smaller relabelled word. -/
  choice : FilterTable
  /-- Side on which two edges may give the same nonblank value. -/
  duplicate : FilterTable

/-- Complement one side of the comparison. -/
@[expose]
def align (h v : ℕ) := if h = 0 then v else both - v

/-- The decisions are zero or one for a single permitted side,
two for a prediction and three for a further comparison. -/
@[expose]
def judge (s : Verdict) (u : FilterTable) (stage h key p : ℕ) (more : Bool) : Bool :=
  let n := u.read 2 key
  n == h || (n == 2 && p ≤ both && s.predict.read 162 (3 * key + stage) == align h p) ||
    (n == 3 && more)

/-- Test whether an unordered edge occurs. -/
@[expose]
def carries (e l : ℕ) : Bool :=
  dsimp% only [NatOps.div, NatOps.mod]
    slot l (e / 4) / 3 == e % 4 || slot l (e % 4) / 3 == e / 4

theorem carries_def (e l : ℕ) :
    carries e l = (slot l (e / 4) / 3 == e % 4 || slot l (e % 4) / 3 == e / 4) := rfl

/-- An edge in one matching must be absent in both directions in the next. -/
@[expose]
def separate (a b : ℕ) : Bool :=
  allBefore (fun i => 12 ≤ slot a i || !carries (4 * i + slot a i / 3) b) 4

/-- Contrast for a single matching. -/
@[expose]
def delta (p l : ℕ) : ℕ := contrast (pair 1 (loops p)) (cross (gather p l))

/-- The further comparison checks every matching disjoint from both earlier ones. -/
@[expose]
def lastTest (s : Verdict) (d : Bool) (m p g h key k a b : ℕ) : Bool :=
  allBefore (fun i =>
    let l := route false i
    !separate a l || !separate b l ||
      judge s s.third 2 h (key + (align h (view d g (delta p l)) <<< 324)) k false)
    (routeCount m false)

/-- Check every matching disjoint from the first. -/
@[expose]
def middleTest (s : Verdict) (d : Bool) (m p g h key k a : ℕ) : Bool :=
  allBefore (fun i =>
    let l := route false i
    let next := key + (align h (view d g (delta p l)) <<< 162)
    !separate a l || judge s s.second 1 h next k (lastTest s d m p g h next k a l))
    (routeCount m false)

/-- Compare the first contrast in one set of time coordinates. -/
@[expose]
def panelTest (s : Verdict) (d : Bool) (m p a g : ℕ) : Bool :=
  let k := view d g (pair 1 (loops p))
  let v := view d g (delta p a)
  let key := NatOps.smaller v (both - v)
  let h := if v < both - v then 0 else 1
  v != both - v && judge s s.first 0 h key k (middleTest s d m p g h key k a)

/-- Include all ties in the choice of time coordinates. -/
@[expose]
def compare (s : Verdict) (d : Bool) (m p a : ℕ) : Bool :=
  panels d (delta p a) (panelTest s d m p a)

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
