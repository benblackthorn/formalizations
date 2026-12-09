module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

public section

/-! The words, periodic correlations and arithmetic conditions used in the census. -/

namespace Census

abbrev Word (n : ℕ) := ZMod n → ZMod 3
abbrev Eisenstein (p : ℕ) := QuadraticAlgebra (ZMod (p * p)) (-1) (-1)

@[expose] noncomputable def omega : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

@[expose] noncomputable def lag {n : ℕ} [NeZero n] (a : Word n) (s : ZMod n) : ℂ :=
  ∑ j, omega ^ (a j).val * star (omega ^ (a (j + s)).val)

@[expose] def Pair {n : ℕ} [NeZero n] (a b : Word n) : Prop :=
  ∀ s : ZMod n, s ≠ 0 → lag a s + lag b s = -2

@[expose] def digits {n : ℕ} [NeZero n] (w : ℕ) : Word n :=
  fun j => ↑(w / 3 ^ j.val)

@[expose] def letter (p : ℕ) (j : ZMod 3) : Eisenstein p :=
  if j = 0 then 1 else if j = 1 then ⟨0, 1⟩ else ⟨-1, -1⟩

@[expose] def residual (p : ℕ) (a : Word 47) (z : Eisenstein p) : ZMod (p * p) :=
  96 - (∑ i : ZMod 47, letter p (a i) * z ^ i.val).norm

@[expose] def sameColumns {n : ℕ} (a b : Word n) (t : ZMod n) : Prop :=
  ∀ j, (a j = b j ∧ a (j+t) = b (j+t)) ∨ (a j = b (j+t) ∧ a (j+t) = b j)

/-- Coefficients in the integral basis 1 and a primitive cube root. -/
abbrev IntegralEisenstein := QuadraticAlgebra ℤ (-1) (-1)

@[expose] def integralLetter (j : ZMod 3) : IntegralEisenstein :=
  if j = 0 then 1 else if j = 1 then ⟨0, 1⟩ else ⟨-1, -1⟩

@[expose] def integralLag {n : ℕ} [NeZero n] (w : Word n) (s : ZMod n) : IntegralEisenstein :=
  ∑ j, integralLetter (w j) * star (integralLetter (w (j + s)))

@[expose] def errorAt {n : ℕ} [NeZero n] (a b : Word n) (s : ZMod n) : IntegralEisenstein :=
  integralLag a s + integralLag b s + 2

/-- Both native coefficients agree with their targets at all nonzero shifts modulo m. -/
@[expose] def congruentLags {n : ℕ} [NeZero n] (m : ℕ) (a b : Word n) : Prop :=
  ∀ s : ZMod n, s ≠ 0 →
    m ∣ (errorAt a b s).re.natAbs ∧ m ∣ (errorAt a b s).im.natAbs

abbrev ModEisenstein (p : ℕ) := QuadraticAlgebra (ZMod p) (-1) (-1)

@[expose] def fieldPower {n p : ℕ} [NeZero n] (w : Word n) (z : ModEisenstein p) : ZMod p :=
  (∑ j : ZMod n, (if w j = 0 then 1 else if w j = 1 then ⟨0, 1⟩ else ⟨-1, -1⟩) *
    z ^ j.val).norm

@[expose] def tenRoot : ModEisenstein 31 := ⟨27, 10⟩
@[expose] def eightRoot : ModEisenstein 73 := ⟨50, 68⟩

/-- Sum the native differences from their targets above one residue modulo a divisor. -/
@[expose] def quotientError {n : ℕ} [NeZero n] (a b : Word n) (d r : ℕ) : IntegralEisenstein :=
  if d = 0 then 0 else
    ∑ i ∈ Finset.range (n / d),
      let s : ZMod n := ↑(r + d*i)
      if s = 0 then 0 else errorAt a b s

@[expose] def exactQuotient {n : ℕ} [NeZero n] (a b : Word n) (d : ℕ) : Prop :=
  ∀ r : Fin d, quotientError a b d r = 0

@[expose] def inventory {n : ℕ} [NeZero n] (w : Word n) (c : ZMod 3) : ℕ :=
  (Finset.univ.filter fun j => w j = c).card

/-- The sum of all letters over an element of a quotient time group. -/
@[expose] def foldedRow {G H : Type*} [Fintype G] [AddCommGroup G] [AddCommGroup H]
    [DecidableEq H] (π : G →+ H) (w : G → ZMod 3) (r : H) : IntegralEisenstein :=
  ∑ j, if π j = r then integralLetter (w j) else 0

/-- Energy at zero lag on the ordinary width-eight quotient. -/
@[expose] def eightEnergy (a b : Word 56) : IntegralEisenstein :=
  let π : ZMod 56 →+ ZMod 8 := (ZMod.castHom (dvd_mul_right 8 7) (ZMod 8)).toAddMonoidHom
  (∑ r : ZMod 8, foldedRow π a r * star (foldedRow π a r)) +
    (∑ r : ZMod 8, foldedRow π b r * star (foldedRow π b r))

end Census
