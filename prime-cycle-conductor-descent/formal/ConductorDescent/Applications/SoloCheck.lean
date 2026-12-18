module

public import ConductorDescent.Applications.SoloPhysical

/-!
# Screening the reconstructed rows

A valid word has a sign at every position. For the assignments
passing this test, sum the same-parity contributions at each of five lags.
-/

public section

namespace ConductorDescent.Solo

open Motion Refinement DigitCheck

/-- Positions where at least one reconstructed entry is not a sign. -/
@[expose]
def failed (q : ℕ) (x : ℕ → Lanes) : ℕ :=
  Plane.anyBit (fun i => ((x i).nz ^^^ DigitCheck.mask q) ||| (x i).two) 29

/-- The same-parity equation at lag t+1. -/
@[expose]
def opposed (M : ℕ → Bool) (q : ℕ) (x : ℕ → Lanes) (t : ℕ) : Lanes :=
  total (fun i =>
    let j := (i + t + 1) % 29
    if M i = M j then diff (times (x i) (x j)) (mark (DigitCheck.mask q)) else blank) 29

/-- Every assignment fails the sign or same-parity test. -/
@[expose]
def check (M : ℕ → Bool) (k d : ℕ) : Bool :=
  let w := weightCard k 5
  let q := w * 2 ^ d
  small M k d == DigitCheck.mask w &&
    let x := phys M k d
    let inv := failed q x
    (inv == DigitCheck.mask q ||
      (inv ||| Plane.anyBit (fun t => (opposed M q x t).nz) 5) == DigitCheck.mask q)

variable {M : ℕ → Bool} {z : Word} {k d p q : ℕ} {x : ℕ → Lanes}

theorem sign_ok {u : Lanes} (hp : p < q) (hu : u.atBit p = 1 ∨ u.atBit p = -1) :
    ¬((u.nz ^^^ DigitCheck.mask q) ||| u.two).testBit p = true := by
  rw [Nat.testBit_or, Nat.testBit_xor, mask_bit hp]
  simp only [Lanes.atBit] at hu
  exact (by decide : ∀ n t s, value n t s = 1 ∨ value n t s = -1 →
    ¬((n ^^ true) || t) = true) _ _ _ hu

private theorem failed_false (h : Input M z) (hp : p < q)
    (hx : ∀ i < 29, (x i).atBit p = z i) : (failed q x).testBit p = false := by
  rw [Bool.eq_false_iff, ne_eq, failed, Plane.anyBit_iff]
  rintro ⟨i, hi, he⟩
  have hz := h.binary i hi
  rw [← hx i hi] at hz
  exact sign_ok hp hz he

private theorem opposed_zero (h : Input M z) (hp : p < q)
    (hx : ∀ i < 29, (x i).atBit p = z i) {t : ℕ} (ht : t < 5) :
    (opposed M q x t).atBit p = 0 := by
  rw [opposed, at_total]
  apply Eq.trans _ (h.quadratic t ht)
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [compareEdge]
  split
  · rw [at_diff, at_times, at_mark, mask_bit hp, ite_eq_left rfl,
      hx _ (Finset.mem_range.mp hi), hx _ (Nat.mod_lt _ (by decide))]
  exact at_blank _

theorem no_input (hk : count M 29 = k) (hc : check M k d = true) : ¬Input M z := by
  intro h
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨p, h'⟩ := h.choice hk
  obtain ⟨i, hi, hx⟩ := h'.recover hc.1
  have hf := failed_false h hi hx
  rcases hc.2 with he | he
  · rw [he, mask_bit hi] at hf
    contradiction
  have hh := congrArg (fun b : ℕ => b.testBit i) he
  simp only [Nat.testBit_or, hf, Bool.false_or, mask_bit hi, Plane.anyBit_iff] at hh
  obtain ⟨t, ht, hn⟩ := hh
  exact (at_nonzero _ _).mp hn (opposed_zero h hi hx ht)

end ConductorDescent.Solo
