module

public import BHT10InversionStatement
public import BHT11AmplifyStatement

/-! The cyclic pair and its even-alphabet border on the printed axes. -/

public section

noncomputable section

namespace BHInversionBorder

open BHT10Inversion (Axis seed tone)
open BHT11Amplify (hadamard)
open scoped ComplexConjugate

/-- The two copies of zero used as marks belong to the upper and left blocks.
Every positive and negative letter occurs at a specified site. -/
@[expose] def normalized (p : ℕ) : Prop :=
  (∀ i, seed p i (false, 0) = 1) ∧ (∀ j, seed p (false, 0) j = 1) ∧
  ∀ x : ZMod p, seed p (false, x) (false, 1) = tone x ∧
    seed p (true, x) (true, 1) = -tone x

/-- Cyclic positions excluding the two border slots. -/
abbrev Cycle (p : ℕ) := ZMod (p - 1)

/-- One border slot added to each of the two cyclic halves. -/
abbrev Positions (p : ℕ) := Bool × Option (Cycle p)

variable {p : ℕ}

/-- Label a core position with the corresponding power of the generator. -/
@[expose] def label (g : (ZMod p)ˣ) (j : Cycle p) : ZMod p := ↑(g ^ j.val)

/-- The same word occurs in both halves. -/
@[expose] def sequence (g : (ZMod p)ˣ) (j : Cycle p) : ℂ := tone (label g j)

/-- Even-alphabet parameters of equation (8) of Kotsireas, Liu and Winterhof. -/
@[expose] def parameters (a b : ℂ) : ℂ × ℂ :=
  ((a - b - conj a - conj b) / 2, (b - a - conj a - conj b) / 2)

/-- With both parameters one, the upper blocks are identical circulants.
The lower pair uses the conjugate transpose and a negated right block. -/
@[expose] def border (S : Cycle p → ℂ) : Matrix (Positions p) (Positions p) ℂ :=
  Matrix.of fun i j =>
    let z := match i.2, j.2 with
      | some r, some c => if i.1 then conj (S (r - c)) else S (c - r)
      | _, _ => 1
    if i.1 && j.1 then -z else z

/-- Explicit bijections send each added slot to zero on its own half. -/
@[expose] def identifies (g : (ZMod p)ˣ) : Prop :=
  ∃ R C : Positions p ≃ Axis p,
    (∀ b, R (b, none) = (b, 0) ∧ C (b, none) = (b, 0)) ∧
    (∀ r, R (false, some r) = (false, label g (-r)) ∧
      R (true, some r) = (true, -label g r)) ∧
    (∀ b c, C (b, some c) = (b, label g c)) ∧
    border (sequence g) = (seed p).submatrix R C

/-- Periodic autocorrelation with the shifted letter conjugated. -/
@[expose] def correlation [NeZero (p - 1)] (S : Cycle p → ℂ) (s : Cycle p) : ℂ :=
  ∑ j, S j * conj (S (j + s))

/-- The repeated word is an even-alphabet Legendre pair. -/
@[expose] def cyclicPair [Fact p.Prime] [NeZero (p - 1)] (g : (ZMod p)ˣ) : Prop :=
  let S := sequence g
  let a := ∑ j, S j
  Fintype.card (Cycle p) = p - 1 ∧ Even (2 * p) ∧ (∀ j, S j ^ (2 * p) = 1) ∧
    a = -1 ∧ parameters a a = (1, 1) ∧
    (∀ s : Cycle p, s ≠ 0 →
      correlation S s = (∑ x : (ZMod p)ˣ, tone ((1 - label g s) * (x : ZMod p))) ∧
      correlation S s = -1 ∧ correlation S s + correlation S s = -2) ∧
    identifies g

/-- The construction works for every generator and such a generator exists. -/
@[expose] def claim : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    let _ : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
    hadamard (seed p) ∧ normalized p ∧ (∀ i j, seed p i j ^ (2 * p) = 1) ∧
      (∃ g : (ZMod p)ˣ, orderOf g = p - 1) ∧
      ∀ g : (ZMod p)ˣ, orderOf g = p - 1 → cyclicPair g

end BHInversionBorder
end
