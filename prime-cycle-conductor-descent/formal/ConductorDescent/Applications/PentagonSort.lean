module

public import ConductorDescent.Applications.NativeChecks

/-!
# Sorted comparisons with retained groups

A row is compared with its opposite using the smaller key.
Keep a whole group for the next stage, discard a group of
plain rows, or certify one strict direction throughout the
group. The two marker columns are part of the proposal.
-/

public section

namespace ConductorDescent.Pentagon.Scan

open OddCatalog Nineteen.SignedKeys


/-- Positions where a bit of the column differs from its next neighbour. -/
@[expose]
def changes (x : ℕ) : ℕ := x ^^^ (x >>> 1)

/-- The two markers and the direction outside the marked groups. -/
@[expose]
def state (a b s i : ℕ) : Bool × Bool × Bool :=
  (a.testBit i, b.testBit i, (a ||| b ||| s).testBit i)

/-- Check adjacent rows, allowing the two marked cases.
The supplied columns are the row, forward and opposite keys,
the retained and plain markers, and the nonplain indicator. -/
@[expose]
def ordered (r f g : ℕ → ℕ) (k n w a b d : ℕ) : Bool :=
  let m := 2^w-1
  let adj := m >>> 1
  let s := gt f g n
  let v := changes a ||| changes b ||| changes (a ||| b ||| s)
  let full := tag r f g k n
  let low := canon f g n
  ((gt (nextRow full) full (k+1+n) &&& adj) == adj) &&
    ((v &&& adj &&& flip (gt (nextRow low) low n)) == 0) &&
    ((b &&& d &&& m) == 0) &&
    (((a ||| b ||| s ||| gt g f n) &&& m) == m)

/-- Consequences of sorting a bank with two marker columns. -/
structure Sorted (r f g : ℕ → ℕ) (k n w a b d : ℕ) : Prop where
  size : w ≤ width
  step : ∀ i, i+1 < w → stamp r f g k n i < stamp r f g k n (i+1)
  same : ∀ i, i+1 < w → value (canon f g n) n i = value (canon f g n) n (i+1) →
    state a b (gt f g n) i = state a b (gt f g n) (i+1)
  plain : ∀ i, i < w → d.testBit i = true → b.testBit i = false
  strict : ∀ i, i < w → a.testBit i = false → b.testBit i = false →
    value f n i ≠ value g n i

variable {r f g : ℕ → ℕ} {k n w a b d : ℕ}

private theorem unchanged {x i : ℕ} (h : (changes x).testBit i = false) :
    x.testBit i = x.testBit (i+1) := by
  rw [changes, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm 1 i] at h
  exact (by decide : ∀ u v : Bool, (u ^^ v) = false → u = v) _ _ h

theorem sorted (hw : w ≤ width) (h : ordered r f g k n w a b d = true) :
    Sorted r f g k n w a b d := by
  simp only [ordered, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hs, hm⟩, hb⟩, hu⟩ := h
  have ha (i : ℕ) (hi : i+1 < w) : Nat.testBit ((2^w-1) >>> 1) i = true := by
    rw [Nat.testBit_shiftRight, Nat.add_comm 1 i, mask_bit hi]
  refine ⟨hw, fun i hi => (next_gt (by omega : i < width)).mp (tested hs (ha i hi)), ?_, ?_, ?_⟩
  · intro i hi he
    have hh : i < width := by omega
    have hn : (gt (nextRow (canon f g n)) (canon f g n) n).testBit i = false := by
      exact Bool.eq_false_iff.mpr fun ht => ((next_gt hh).mp ht).ne he
    have hv := congrArg (fun x : ℕ => x.testBit i) hm
    simp only [Nat.testBit_and, Nat.testBit_or, flip_bit hh, hn, ha i hi,
      Bool.not_false, Bool.and_true, Nat.zero_testBit, Bool.or_eq_false_iff] at hv
    rw [state, state, unchanged hv.1.1, unchanged hv.1.2, unchanged hv.2]
  · intro i hi hd
    have hv := congrArg (fun x : ℕ => x.testBit i) hb
    simpa only [Nat.testBit_and, mask_bit hi, hd, Bool.and_true, Nat.zero_testBit] using hv
  intro i hi hm hb
  have ht := tested hu (mask_bit hi)
  simp only [Nat.testBit_or, hm, hb, Bool.false_or, Bool.or_eq_true, polarity (hi.trans_le hw)]
    at ht
  exact ht.elim (fun hl => hl.ne') (fun hl => hl.ne)

end ConductorDescent.Pentagon.Scan
