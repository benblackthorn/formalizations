module

public import ConductorDescent.Applications.PentagonScore

/-!
# The window coordinate and the reported record

Use the smaller of the two histories as window coordinate.
The record for the next stage includes both halves of the
child layout, both histories, and the inherited activity.
-/

public section

namespace ConductorDescent.Pentagon.Check

open Binary Grid OddCatalog Nineteen.SignedKeys


/-- Number of places in a reported record. -/
@[expose]
def outputSize (s : Stage) :=
  (s.span+s.span) + (s.keyBits+(s.keyBits+1))

namespace Sheet

variable (b : Sheet) (s : Stage)

/-- The lower comparison key. -/
@[expose]
def stamp := canon (b.key s false) (b.key s true) s.keyBits

/-- Lower and upper bounds on the window. -/
@[expose]
def band (lo hi : ℕ) :=
  let left := if lo = 0 then space else flip (gt (fill lo) (b.stamp s) s.keyBits)
  let right := if hi < 2^s.keyBits then gt (fill hi) (b.stamp s) s.keyBits else space
  left &&& right

/-- Activity column carried from the parent. -/
@[expose]
def active := b.fetch s (fun r => piece r (s.span+s.past+s.past) 1)

/-- The columns retained for the next resolution. -/
@[expose]
def payload :=
  let a := combine s.span b.raw (b.rest s)
  let z := combine s.keyBits (b.key s true) (b.active s)
  combine (s.span+s.span) a (combine s.keyBits (b.key s false) z)

variable {s : Stage} {b : Sheet} {i lo hi : ℕ}

theorem Fits.inside (hf : Fits b s i) (hs : s.Basis) (hq : s.q ≤ 100)
    (hl : lo < 2^s.keyBits) (ht : (b.band s lo hi).testBit i = true) :
    lo ≤ s.test.zone (b.code s i) ∧ s.test.zone (b.code s i) < hi := by
  have he : value (b.stamp s) s.keyBits i = s.test.zone (b.code s i) := by
    rw [stamp, minimum hf.small, hf.read_key hs hq, hf.read_key hs hq]
    rfl
  rw [band, Nat.testBit_and, Bool.and_eq_true] at ht
  rw [← he]
  constructor
  · by_cases hz : lo = 0
    · rw [hz]; exact Nat.zero_le _
    have hh := ht.1
    rwa [ite_eq_right hz, le_bit hf.small, read_fill hf.small hl] at hh
  by_cases hh : hi < 2^s.keyBits
  · have hu := ht.2
    rwa [ite_eq_left hh, polarity hf.small, read_fill hf.small hh] at hu
  exact (read_lt _ _ _).trans_le (Nat.le_of_not_gt hh)

theorem Fits.read_active (hf : Fits b s i) :
    value (b.active s) 1 i = s.active (b.code s i) :=
  read_fetch hf.small hf.listed _ (piece_lt _ _ _)

theorem Fits.active_bit (hf : Fits b s i) (ha : s.active (b.code s i) = 1) :
    (b.active s 0).testBit i = true := by
  rw [← read_bit (b.active s) i (by decide : 0 < 1), hf.read_active, ha]
  decide

theorem Fits.output (hf : Fits b s i) (hs : s.Basis) (hq : s.q ≤ 100) :
    s.emit (b.code s i) = value (b.payload s) (outputSize s) i := by
  rw [payload, outputSize, read_combine, read_combine, read_combine, read_combine,
    read_layout, hf.read_rest, hf.read_key hs hq, hf.read_key hs hq, hf.read_active]
  rfl

end Sheet

end ConductorDescent.Pentagon.Check
