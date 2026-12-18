module

public import ConductorDescent.Applications.PentagonForm

/-!
# The four scores and their complements

The parent term contributes with a minus sign. Subtract
it from twice the first-child contribution, then multiply
the evaluations at inverse characters.
-/

public section

namespace ConductorDescent.Pentagon.Check

open Binary Grid OddCatalog Nineteen.SignedKeys


namespace Sheet

variable (b : Sheet) (s : Stage)

/-- Combine the new evaluation with its parent evaluation. -/
@[expose]
def factor (h : ℕ) (rev : Bool) :=
  let a := b.linear s h rev
  let u := b.fetch s (fun r => (s.p - s.linear r h rev) % s.p)
  plus s.p s.places u (plus s.p s.places a a)

/-- Product of the two linear terms. -/
@[expose]
def score (h : ℕ) := product s.p s.places (b.factor s h false) (b.factor s h true)

/-- Take the product or its opposite at total fifty. -/
@[expose]
def entry (back : Bool) (h : ℕ) :=
  if back then opposite s.p s.places (b.score s h) else b.score s h

/-- The history carried by the parent. -/
@[expose]
def previous (back : Bool) := b.fetch s (fun r =>
  piece r (if back then s.span+s.past else s.span) s.past)

/-- The new history with the four most recent samples in the low places. -/
@[expose]
def key (back : Bool) :=
  combine (4*s.places) (fields s.places (b.entry s back)) (b.previous s back)

variable {s : Stage} {b : Sheet} {i : ℕ}

theorem Fits.read_factor (hf : Fits b s i) (hs : s.Basis) (hq : s.q ≤ 100)
    (h : ℕ) (rev : Bool) :
    value (b.factor s h rev) s.places i = s.factor (b.code s i) h rev := by
  let u := fun r => (s.p - s.linear r h rev) % s.p
  have hu (r : ℕ) : u r < s.p := Nat.mod_lt _ hs.ppos
  have he := read_fetch hf.small hf.listed u ((hu _).trans_le hs.fits)
  have hx := read_linear hf.small hs hq b h rev
  have hy := hx.trans_lt (Stage.linear_lt hs _ _ _)
  have hz := read_plus hf.small hs.fits hy hy
  rw [factor, read_plus hf.small hs.fits (he.trans_lt (hu _))
    (hz.trans_lt (Nat.mod_lt _ hs.ppos)), he, hz, hx]
  unfold u
  rw [Nat.mod_add_mod, Nat.add_mod_mod, ← two_mul, Stage.factor]

theorem Fits.read_score (hf : Fits b s i) (hs : s.Basis) (hq : s.q ≤ 100) (h : ℕ) :
    value (b.score s h) s.places i = s.score (b.code s i) h := by
  have hx := hf.read_factor hs hq h false
  have hb : s.factor (b.code s i) h false < s.p := Nat.mod_lt _ hs.ppos
  rw [score, read_product hf.small hs.fits (hx.trans_lt hb), hx, hf.read_factor hs hq,
    Stage.score]

theorem Fits.read_entry (hf : Fits b s i) (hs : s.Basis) (hq : s.q ≤ 100)
    (back : Bool) (h : ℕ) :
    value (b.entry s back h) s.places i = s.entry (b.code s i) back h := by
  cases back
  · exact hf.read_score hs hq h
  have hx := hf.read_score hs hq h
  simp only [entry, Stage.entry, ite_true, read_opposite hf.small hs.fits hs.large
    (hx.trans_lt (Stage.score_lt hs _ _)), hx]

theorem Fits.read_key (hf : Fits b s i) (hs : s.Basis) (hq : s.q ≤ 100) (back : Bool) :
    value (b.key s back) s.keyBits i = s.key (b.code s i) back := by
  have he : value (b.previous s back) s.past i = s.previous (b.code s i) back :=
    read_fetch hf.small hf.listed _ (piece_lt _ _ _)
  rw [key, Stage.keyBits, read_combine, read_fields hs.places, he, Stage.key]
  simp only [hf.read_entry hs hq]

end Sheet

end ConductorDescent.Pentagon.Check
