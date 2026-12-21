module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/
public import OAITensorDiagonalDisk
public import OAITensorDiagonalSeparatorSpec

import OAITensorDiagonalDiskBasic

/-!
# Interfaces for disk theorems

* `HasOpenLift`: ordering exposed stubs for substitution
* `SparseGenus`: sparse minors from low rank
* `HasPanelCert`: locally certifiable disk/terminals

-/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Asserts that every stub set of a finite connected port map admits an order with `OpenLift`. -/
class HasOpenLift : Prop where
  order {V : Type} [Finite V] (G : Map V) (conn : G.Preconn)
      (S : Dart V → Prop) (fixed : ∀ d, S d → G.flip d = d) :
    ∃ (k : ℕ) (stub : Fin k → Dart V), Function.Injective stub ∧
      (∀ d, d ∈ Set.range stub ↔ S d) ∧ G.OpenLift (List.ofFn stub)

/-- Asserts that a finite port map with `Limited k`
satisfies the minor sparsity bound `Sparse k`. -/
class SparseGenus : Prop where
  sparse {V : Type} [Finite V] {G : Map V} {k : ℕ} :
    G.Limited k → G.Sparse k

set_option linter.concreteInstances false in
theorem Map.Panel.sparse [SparseGenus] {V : Type} [Finite V] {G : Map V}
    {b : ℕ} {terminal : V → Option (Fin b)} (h : G.Panel terminal) :
    G.Sparse 0 :=
  SparseGenus.sparse h.limited

/-- A finite vertex labeling scheme with a local test for panels
of at most `M` vertices and `b` terminals. Soundness assumes exactly one
vertex carries terminal zero. -/
structure PanelCert (M b : ℕ) [NeZero b] where
  /-- The finite type of labels the scheme assigns to vertices. -/
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+b+2)^1000
  /-- The local acceptance predicate on a vertex environment
  with optional terminal numbers and labels. -/
  test : Env (Option (Fin b) × alphabet) → Prop
  /-- Assigns each label a vertex name in `Fin M`. -/
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hm : Nat.card V ≤ M) (h : G.Panel terminal) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun x => (terminal x,c x)) v)
  sound {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hr : ∃! v, terminal v = some 0)
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) :
    G.Panel terminal ∧ Function.Injective (fun v => name (c v)) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) (v : V) :
    ∃ w, terminal w = some 0

attribute [instance] PanelCert.finite

/-- Asserts that a panel labeling scheme exists for each
vertex bound and each positive terminal count. -/
class HasPanelCert : Prop where
  scheme (M b : ℕ) [NeZero b] : Nonempty (PanelCert M b)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
