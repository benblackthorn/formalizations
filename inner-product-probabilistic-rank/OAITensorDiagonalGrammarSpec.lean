module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/

public import OAITensorDiagonalPatchSpec
public import OAITensorDiagonalGrammarKnit
public import OAITensorDiagonalScale
public import OAITensorDiagonalNear

/-!
# Disk compression for the crossing obstruction

This part adapts the framed-map compression and diagonal theorem in
*Exponential approximate stabilizer rank and Pauli tests for product states*.
Compare the earlier planar-map architecture in OpenAI Math under
`OAI/LinearAlgebra/SpectralBooks`. Two changes:
* The patch rule is modular here (numerics adapted from
  *Robust Euclidean tensor costs and coefficient lower bounds for arithmetic circuits*).
* We use a grammar generating open disk maps via balanced multisets of finite local
  records. This gives a particularly simple interface on the computation side,
  without isomorphism classes or multiplicity factors.

This file states the compression theorem. It is a pointwise statement, for any tuple
of small disk maps ("slabs") with at least one terminal each and any setting of all
their terminal bits, and for *one* external dyadic factor `2^j` with `j ≤ 0` on the
whole tuple. It applies even if the tuple is assembled from terms in some larger sum.
The compressed data works for all such evaluations within a fixed bound on the total
number of terminals.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Disk slab: signed sum on a fixed graph. -/
structure Slab (b : ℕ) where
  /-- Gives the finite type of vertices of the slab. -/
  V : Type
  [finite : Finite V]
  /-- Gives the slab's combinatorial map on its vertex type `V`. -/
  G : Map V
  /-- Assigns each slab vertex its optional terminal index in `Fin b`. -/
  terminal : V → Option (Fin b)
  panel : G.Panel terminal
  /-- Assigns the local rule whose states and messages are used at each slab vertex. -/
  rule : V → LocalRule
  /-- Gives the bit exposed by a vertex in a given state when that vertex is a terminal. -/
  bit : (v : V) → (rule v).state → Bool

attribute [instance] Slab.finite

namespace Slab

variable {b : ℕ} (s : Slab b)

/-- Holds when the slab has at most `n` vertices and every local rule is `Small w`. -/
structure Small (n w : ℕ) : Prop where
  size : Nat.card s.V ≤ n
  small (v : s.V) : (s.rule v).Small w

theorem Small.mono {s : Slab b} {n w n' w' : ℕ} (h : s.Small n w)
    (hn : n ≤ n') (hw : w ≤ w') : s.Small n' w' :=
  ⟨h.size.trans hn, fun v => (h.small v).mono hw⟩

open Classical in
/-- Sum of products of local weights over state assignments that match the map and
expose the bits `x`. -/
@[expose]
def value (x : Fin b → Bool) : ℤ :=
  ∑ᶠ u : ∀ v, (s.rule v).state,
    if s.G.Match (LocalRule.messages s.rule u) ∧
        (∀ v i, s.terminal v = some i → s.bit v (u v) = x i)
    then ∏ᶠ v, (s.rule v).wt (u v)
    else 0

end Slab

namespace Grammar

/-- Record and socket encodability. -/
structure Tiny {b : ℕ} {D : Type} (L : Kit b D) (width height : ℕ) : Prop where
  records : Nat.card L.R ≤ 2^width
  finiteKey : Finite L.K
  alphabet : Nat.card L.K ≤ 2^width
  charge (r : L.R) (d : D) : |L.charge r d| ≤ 2^height

/-- Result of compressing a library of slabs. -/
structure Compression (s : Scale) (z t : ℕ) {A : Type} {b : A → ℕ}
    (S : ∀ a, Slab (b a)) where
  /-- Gives the finite type indexing the cost coordinates shared by the compressed library. -/
  D : Type
  [finite : Finite D]
  dim : Nat.card D ≤ s.B 1
  /-- Gives the gate shared by the compressed kits when evaluating a bundle. -/
  costGate : CostGate D
  slope (d : D) : |costGate.slope d| ≤ 1
  limit (d : D) : |costGate.limit d| ≤ s.D
  /-- Assigns each slab in the library its compressed kit with the same terminal count. -/
  kit (a : A) : Kit (b a) D
  tiny (a : A) : Tiny (kit a) (s.B (t+100)) (s.B 1)
  near {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
      Near (err (s.N * s.B z * s.B 1))
        ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
        (bundleValue (fun i => kit (a i)) costGate x j)
  bounds {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0)
      (c : ∀ i, (kit (a i)).Cfg (x i)) :
      let cost := ∑ i, (kit (a i)).cost (c i).rows
      costGate.Accept j cost →
        (∑ i, (c i).rows.card ≤ s.N * s.B z * s.B 1) ∧
        -(s.D:ℤ) ≤ costGate.exponent j cost ∧ costGate.exponent j cost ≤ 0

attribute [instance] Compression.finite

end Grammar

/-- For `t ≥ 100` and sufficiently large `s.T`, compress small slabs (size `B p`,
width `B t`) with at least one terminal each into kits. Each record and socket key
fits in `B (t+100)` bits. Each charge coordinate has absolute value at most `2^(B 1)`.

For any tuple with at most `M = N * B z` terminals in total, at fixed terminal
bits and with an external factor `2^j` for `j ≤ 0`, the tuple of kits approximates
the scaled product of slab values (up to even integers and tiny errors). Each term
accepted by the cost gate uses at most `M * B 1` records across all slabs. -/
@[expose]
def HasCompression : Prop :=
  ∀ p z t : ℕ, 100 ≤ t →
    ∃ T : ℕ, ∀ (s : Scale), T ≤ s.T →
      ∀ {A : Type} {b : A → ℕ} (S : ∀ a, Slab (b a))
        (_ : ∀ a, 0 < b a)
        (_ : ∀ a, (S a).Small (s.B p) (s.B t)),
      Nonempty (Grammar.Compression s z t S)

/-- Assembly node. -/
@[expose]
def PatchImpliesCompression : Prop := PatchRule → HasCompression

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
