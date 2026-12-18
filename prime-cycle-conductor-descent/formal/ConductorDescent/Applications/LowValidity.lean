module

public import ConductorDescent.Applications.LowContent
public import ConductorDescent.Applications.LowSkewBits
public import ConductorDescent.Applications.LowClockBits
public import ConductorDescent.Applications.LowSeats

/-!
# Region checks for candidate rows

A bank must satisfy the normalization and visibility conditions
throughout. Compare the eighteen signature bits with each endpoint
to certify its range.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

open OddCatalog Nineteen.Columns SignedKeys

/-- Rows with signature below n. -/
@[expose]
def below (b : Bank) (n : ℕ) :=
  if n < 2^18 then
    gt (fun j => if n.testBit j then space else 0) (signature b 1) 18
  else space

/-- All tests on single rows of a window. -/
@[expose]
def region (b : Bank) (start len : ℕ) :=
  content b &&& visible b 1 4 &&& visible b 2 3 &&&
  (free b ||| repeatMask b) &&& (prompt b ||| before b 9) &&&
  flip (below b start) &&& below b (start+len)

private theorem numeral (x n : ℕ) : rank x.testBit n = x % (2^n) := by
  induction n with
  | zero => simp [rank, Nat.mod_one]
  | succ n ih =>
    rw [rank, ih, Nat.pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
    have he : x / 2^n % 2 = 0 ∨ x / 2^n % 2 = 1 := by omega
    rcases he with h | h <;> simp [h]

variable {b : Bank} {i start len : ℕ}

private theorem below_bit (h : Valid b i) (n : ℕ) :
    (below b n).testBit i = true ↔ score (row b i) 1 < n := by
  rw [below]
  split
  · next hn =>
    have he : value (fun j => if n.testBit j then space else 0) 18 i = n := by
      refine Eq.trans ?_ (Nat.mod_eq_of_lt hn)
      rw [← numeral]
      apply rank_congr
      intro j _
      cases he : n.testBit j <;> simp [he, space_bit h.1]
    rw [polarity h.1, signature_value h, Nat.cast_one, he]
  next hn =>
    rw [space_bit h.1]
    exact iff_of_true rfl ((rank_bound _ 18).trans_le (Nat.le_of_not_lt hn))

theorem region_ok (hi : i < width) (ht : (region b start len).testBit i = true) :
    Valid b i ∧ Candidate (row b i) ∧
      start ≤ score (row b i) 1 ∧ score (row b i) 1 < start+len := by
  simp only [region, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨hc, h₁⟩, h₂⟩, hf⟩, hp⟩, hl⟩, hu⟩ := ht
  obtain ⟨h, hg, hz, hr⟩ := content_ok hi hc
  rw [flip_bit hi, Bool.not_eq_true'] at hl
  have hb : Both (row b i) := by
    constructor
    · simpa only [Nat.cast_one, Nat.cast_ofNat] using visible_ok h 1 4 h₁
    simpa only [Nat.cast_ofNat] using visible_ok h 2 3 h₂
  have ht' := hf.imp (free_bit h).mp (repeated_ok h)
  have hm : Prompt (row b i) ∨ Silent (row b i) := hp.imp (prompt_bit h).mp (before_bit h 9).mp
  refine ⟨h, ⟨hg, hb, hz, hr, ht', hm⟩, Nat.le_of_not_gt ?_, (below_bit h _).mp hu⟩
  exact fun hn => Bool.false_ne_true (hl.symm.trans ((below_bit h _).mpr hn))

end ConductorDescent.Nineteen.Low.Check
