module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Relation

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus

/-- Algebraic integers in the designated embedded field, with no extension of a place. -/
noncomputable abbrev integers (K : Subfield ℂ) : Subring ℂ :=
  K.toSubring ⊓ (integralClosure ℤ ℂ).toSubring

variable {n : ℕ} [NeZero n]

/-- Cyclic character with the specified frequency and root. -/
noncomputable abbrev character (ω : ℂ) (k j : ZMod n) : ℂ := (ω ^ k.val) ^ j.val

/-- Sum of the input against the given cyclic character. -/
noncomputable abbrev transform (ω : ℂ) (x : ZMod n → ℂ) (k : ZMod n) : ℂ :=
  ∑ j, character ω k j * x j

/-- Squared modulus of a transform coefficient as a complex number. -/
noncomputable abbrev energy (ω : ℂ) (x : ZMod n → ℂ) (k : ZMod n) : ℂ :=
  transform ω x k * (starRingEnd ℂ) (transform ω x k)

/-- Cyclic sum of shifted values divided by the original values. -/
noncomputable abbrev lag (x : ZMod n → ℂ) (h : ZMod n) : ℂ :=
  ∑ j, x (j + h) / x j

/-- Character transform of the cyclic ratio sums. -/
noncomputable abbrev profile (ω : ℂ) (x : ZMod n → ℂ) : ZMod n → ℂ :=
  transform ω (lag x)

/-- An edge is a common *nonzero* residue at one prime over the chosen divisor.
The two displayed lifts lie in the same ring of integers. -/
@[expose] def edge (K : Subfield ℂ) (w : ZMod n → ℂ) (k l : ZMod n) : Prop :=
  k ≠ l ∧ ∃ q a m : ℕ, q.Prime ∧ 0 < a ∧ n = q ^ a * m ∧ ¬q ∣ m ∧
    k.val % m = l.val % m ∧ ∃ P : Ideal (integers K), P.IsPrime ∧ (q : integers K) ∈ P ∧
    ∃ u v : integers K, (u : ℂ) = w k ∧ (v : ℂ) = w l ∧
      Ideal.Quotient.mk P u = Ideal.Quotient.mk P v ∧ Ideal.Quotient.mk P u ≠ 0

/-- The union of edges over all places is connected. -/
@[expose] def connected (K : Subfield ℂ) (w : ZMod n → ℂ) : Prop :=
  ∀ k l, Relation.EqvGen (edge K w) k l

/-- Every entry has finite multiplicative order. -/
@[expose] def torsion (x : ZMod n → ℂ) : Prop := ∀ j, IsOfFinOrder (x j)

/-- The nonzero slope equations retain the actual lag labels and the original entries. -/
@[expose] def vanishing (x : ZMod n → ℂ) (b : ZMod n → ℤ) : Prop :=
  ∀ (h : ZMod n) (r : ℤ), r ≠ 0 →
    (∑ j, if b (j + h) - b j = r then x (j + h) / x j else 0) = 0

/-- Full rank criterion before choosing any minor. -/
@[expose] def noSlopes (x : ZMod n → ℂ) : Prop :=
  ∀ b : ZMod n → ℤ, b 0 = 0 → vanishing x b → ∀ j, b j = 0

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus
