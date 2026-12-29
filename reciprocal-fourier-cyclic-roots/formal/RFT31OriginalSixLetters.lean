module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

/- The six pairs of words are indexed from 0 to 5 without taking an orbit quotient. -/
namespace RFT31.OriginalSix

/-- Positions in a word of length 26. -/
abbrev Label := Fin 26
/-- Finite subset of the 26 frequency labels. -/
abbrev Mask := Finset Label

/-- Colour and integer height at each position of a word. -/
structure Literal where
  /-- Root exponent of each literal letter. -/
  colour : Label → ℕ
  /-- Signed parameter exponent of each literal letter. -/
  height : Label → ℤ

/-- Colours and heights of the first word of family 30. -/
@[expose] def p30A : Literal where
  colour := ![11, 11, 11, 0, 3, 4, 3, 7, 8, 4, 7, 11, 3, 7, 7, 7, 0, 3, 8, 3, 11, 4, 8, 11, 7, 3]
  height := ![1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1]

/-- Colours and heights of the second word of family 30. -/
@[expose] def p30B : Literal where
  colour := ![0, 11, 11, 11, 3, 7, 11, 8, 4, 11, 3, 8, 3, 0, 7, 7, 7, 3, 11, 7, 4, 8, 7, 3, 4, 3]
  height := ![0, -1, -1, -1, -1, -1, -1, 0, 0, -1, -1, 0, -1,
    0, -1, -1, -1, -1, -1, -1, 0, 0, -1, -1, 0, -1]

/-- Colours and heights of the first word of family 31. -/
@[expose] def p31A : Literal where
  colour := ![0, 0, 3, 9, 4, 8, 3, 9, 11, 1, 4, 8, 4, 8, 7, 5, 7, 5, 3, 9, 11, 1, 7, 5, 11, 1]
  height := ![0, 0, -1, -1, 0, 0, -1, -1, -1, -1, 0, 0, 0,
    0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

/-- Colours and heights of the second word of family 31. -/
@[expose] def p31B : Literal where
  colour := ![3, 9, 0, 0, 7, 5, 11, 1, 7, 5, 3, 9, 11, 1, 11, 1, 8, 4, 8, 4, 7, 5, 3, 9, 8, 4]
  height := ![1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0]

/-- Colours and heights of the first word of family 32. -/
@[expose] def p32A : Literal where
  colour := ![0, 0, 11, 1, 3, 9, 11, 1, 8, 4, 3, 9, 3, 9, 7, 5, 7, 5, 11, 1, 8, 4, 7, 5, 8, 4]
  height := ![0, 0, -1, -1, -1, -1, -1, -1, 0, 0, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 0, 0, -1, -1, 0, 0]

/-- Colours and heights of the second word of family 32. -/
@[expose] def p32B : Literal where
  colour := ![11, 1, 11, 1, 3, 9, 3, 9, 4, 8, 7, 5, 3, 9, 7, 5, 0, 0, 4, 8, 11, 1, 4, 8, 7, 5]
  height := ![1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1]

/-- Colours and heights of the first word of family 33. -/
@[expose] def p33A : Literal where
  colour := ![0, 11, 11, 11, 3, 7, 11, 4, 8, 11, 3, 4, 3, 0, 7, 7, 7, 3, 11, 7, 8, 4, 7, 3, 8, 3]
  height := ![0, -1, -1, -1, -1, -1, -1, 0, 0, -1, -1, 0, -1,
    0, -1, -1, -1, -1, -1, -1, 0, 0, -1, -1, 0, -1]

/-- Colours and heights of the second word of family 33. -/
@[expose] def p33B : Literal where
  colour := ![11, 11, 11, 0, 3, 8, 3, 7, 4, 8, 7, 11, 3, 7, 7, 7, 0, 3, 4, 3, 11, 8, 4, 11, 7, 3]
  height := ![1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1]

/-- Colours and heights of the first word of family 34. -/
@[expose] def p34A : Literal where
  colour := ![0, 3, 4, 3, 1, 8, 4, 7, 5, 3, 1, 7, 1, 0, 9, 8, 9, 11, 4, 8, 5, 7, 9, 11, 5, 11]
  height := ![0, -1, 0, -1, -1, 0, 0, -1, -1, -1, -1, -1, -1,
    0, -1, 0, -1, -1, 0, 0, -1, -1, -1, -1, -1, -1]

/-- Colours and heights of the second word of family 34. -/
@[expose] def p34B : Literal where
  colour := ![0, 9, 4, 9, 7, 8, 4, 1, 11, 9, 7, 1, 7, 0, 3, 8, 3, 5, 4, 8, 11, 1, 3, 5, 11, 5]
  height := ![0, -1, 0, -1, -1, 0, 0, -1, -1, -1, -1, -1, -1,
    0, -1, 0, -1, -1, 0, 0, -1, -1, -1, -1, -1, -1]

/-- Colours and heights of the first word of family 35. -/
@[expose] def p35A : Literal where
  colour := ![0, 11, 5, 11, 9, 7, 5, 4, 8, 11, 9, 4, 9, 0, 1, 7, 1, 3, 5, 7, 8, 4, 1, 3, 8, 3]
  height := ![0, -1, -1, -1, -1, -1, -1, 0, 0, -1, -1, 0, -1,
    0, -1, -1, -1, -1, -1, -1, 0, 0, -1, -1, 0, -1]

/-- Colours and heights of the second word of family 35. -/
@[expose] def p35B : Literal where
  colour := ![11, 1, 3, 5, 11, 5, 0, 9, 8, 9, 7, 4, 8, 1, 11, 9, 7, 1, 7, 0, 3, 4, 3, 5, 8, 4]
  height := ![1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0]

/-- The six pairs of literal words for families 30 through 35. -/
@[expose] def six : Fin 6 → Bool → Literal :=
  ![fun b => if b then p30B else p30A,
    fun b => if b then p31B else p31A,
    fun b => if b then p32B else p32A,
    fun b => if b then p33B else p33A,
    fun b => if b then p34B else p34A,
    fun b => if b then p35B else p35A]

noncomputable section

/-- Root power times the parameter raised to the letter height. -/
@[expose] def letter (r : Literal) (q z : ℂ) (j : Label) : ℂ :=
  q ^ r.colour j * z ^ r.height j

/-- Double sum of frequency and letter ratios at a single label. -/
@[expose] def lagAt (r : Literal) (q ω z : ℂ) (k : Label) : ℂ :=
  ∑ i : Label, ∑ j : Label,
    (ω ^ (k.val * i.val) / ω ^ (k.val * j.val)) *
    (letter r q z i / letter r q z j)

/-- Masked sum of the lag expressions minus 26 times the target. -/
@[expose] def residual (r : Literal) (q ω z : ℂ) (S : Mask) (tgt : ℤ) : ℂ :=
  (∑ k ∈ S, lagAt r q ω z k) - 26 * (tgt : ℂ)

/-- Only torsion. The displayed source is not a theorem about arbitrary z. -/
@[expose] def Avoids (r : Literal) : Prop :=
  ∀ (q ω z : ℂ), IsPrimitiveRoot q 12 → IsPrimitiveRoot ω 26 →
    (∃ n : ℕ, 0 < n ∧ z ^ n = 1) →
    ∀ (S : Mask), 0 < S.card → S.card < 26 →
      ∀ tgt : ℤ, residual r q ω z S tgt ≠ 0

end

/-- Masked target imbalance with the correction at frequency zero. -/
@[expose] def mass (S : Mask) (tgt : ℤ) : ℤ :=
  27 * (S.card : ℤ) - 26 * (if (0 : Label) ∈ S then 1 else 0) - 26 * tgt

theorem mass_ne (S : Mask) (tgt : ℤ) (hs : 0 < S.card) (hl : S.card < 26) :
    mass S tgt ≠ 0 := by
  intro h
  unfold mass at h
  have hdiv : ∃ k : ℤ, (S.card : ℤ) = 26 * k := by
    refine ⟨tgt + (if (0 : Label) ∈ S then 1 else 0) - (S.card : ℤ), ?_⟩
    omega
  obtain ⟨k, hk⟩ := hdiv
  omega

end RFT31.OriginalSix
