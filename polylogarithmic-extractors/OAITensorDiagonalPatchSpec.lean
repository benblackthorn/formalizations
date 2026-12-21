module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/

public import OAITensorDiagonalDisk
public import OAITensorDiagonalPatchLocal
public import OAITensorDiagonalPatchCrossing

/-!
# Patch rule

For a fixed size bound and sufficiently large input width bound `w`, every
patch within those bounds with at least one designated leg can be replaced
by a short signed sum of disk patches of size linear in the number of legs,
with dyadic factors. The legs can be ordered arbitrarily.

Ordinarily the replacement respects a narrow width cap; exceptionally,
at the edges of the exponent window, greater widths are permitted.
Unlike `CrossingRule`, `PatchRule` asks for exact equality. This is
convenient when composing many replacements.

This is a modular variant of the patch theorem in OpenAI,
*Exponential approximate stabilizer rank and Pauli tests for product
states*.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Patch

/-- Replacement summand with `s` legs. -/
structure Piece (s : ℕ) where
  /-- The number of vertices in the piece, at most three times its number of legs. -/
  n : ℕ
  size : n ≤ 3*s
  /-- The piece's map on the vertex set `Fin n`. -/
  G : Map (Fin n)
  /-- The local rule assigned to each vertex of the piece. -/
  rule : Fin n → LocalRule
  /-- Assigns each leg index a distinct dart fixed by the piece's map involution. -/
  leg : Fin s → Dart (Fin n)
  inj : Function.Injective leg
  fixed (i : Fin s) : G.flip (leg i) = leg i
  preconn : G.Preconn
  disk : G.Disk (List.ofFn leg)
  /-- The integer exponent `e` in the factor `2^e` multiplying the piece's partition function. -/
  e : ℤ

namespace Piece

variable {s : ℕ}

/-- Integer-valued partition function, without the factor of `2^e`. -/
@[expose]
def eval (t : Piece s) : (Fin s → ℕ × ℕ) → ℤ :=
  t.G.partition t.rule t.leg

/-- Bounds the piece's exponent and rule widths, with a tighter
width cap strictly inside the inner exponent window. -/
structure Bounds (t : Piece s) (K M L H w : ℕ) : Prop where
  lower : -(L:ℤ)*w ≤ t.e
  upper : t.e ≤ ((H:ℤ)+M)*w
  wide (v : Fin t.n) : (t.rule v).Small (1000*(K+1)*w)
  narrow : (-(L:ℤ)+M)*w < t.e → t.e < H*w → ∀ v, (t.rule v).Small (1000*w)

end Piece

/-- All patches of size at most `K` and width at most `w` with at least one
designated leg expand within the given budgets. -/
@[expose]
def CanExpand (K M L H w : ℕ) : Prop :=
  ∀ {V : Type} [Finite V] (_ : Nat.card V ≤ K)
    (G : Map V) (r : V → LocalRule) (_ : ∀ v, (r v).Small w)
    {s : ℕ} (_ : 0 < s)
    (leg : Fin s → Dart V)
    (_ : Function.Injective leg)
    (_ : ∀ i, G.flip (leg i) = leg i),
    ∃ (c : ℕ) (t : Fin c → Piece s),
      c ≤ 2^(2*w) ∧
      (∀ i, (t i).Bounds K M L H w) ∧
      ∀ x : Fin s → ℕ × ℕ, (G.partition r leg x : ℝ) =
        ∑ i, (2 : ℝ) ^ (t i).e * (t i).eval x

end Patch

/-- For each `K`, some `M > 0` allows exact expansion for
each `L,H > 2*M` once `w` is large enough. -/
@[expose]
def PatchRule : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, 0 < M ∧
    ∀ L H : ℕ, 2*M < L → 2*M < H →
      ∀ᶠ w in Filter.atTop, Patch.CanExpand K M L H w

/-- Assembly node supplying the patch rule from the crossing rule. -/
@[expose]
def CrossingImpliesPatch : Prop :=
  CrossingRule → PatchRule

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
