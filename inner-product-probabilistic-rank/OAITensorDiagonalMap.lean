module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Port maps

Basic API for the diagonal argument. A port map `G : Map V` is a multigraph on
`V`, with each vertex carrying four ports. Ports (`Port`) are numbered in cyclic
order 0–3 at each vertex. The datum of vertex plus port is a dart (`Dart V`).
The darts are paired by an involution `G.flip`, with the convention that a fixed
point denotes an unpaired port (stub).

All definitions here are combinatorial. Cf. the `PortGraph` API in
`OAI.LinearAlgebra.SpectralBooks`; we use fixed slots and no independent edge
type. Connectivity does not take into account the cyclic order.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- The type of four ports numbered from zero to three in cyclic order. -/
abbrev Port := Fin 4
/-- The type of darts, each consisting of a vertex and one of its ports. -/
abbrev Dart (V : Type) := V × Port

variable {I V W α β : Type}

/-- Applies a vertex map to a dart and keeps its port. -/
abbrev onDart (f : V → W) (d : Dart V) : Dart W := (f d.1, d.2)

/-- A four-port multigraph on `V` with an involution pairing darts and fixing stubs. -/
@[ext (iff := false)] structure Map (V : Type) where
  /-- Sends each dart to its partner in the map and fixes each unpaired dart. -/
  flip : Dart V → Dart V
  involutive : Function.Involutive flip

/-- Local environment of a vertex: its own label and the four peer labels with their ports.
Stub peers are flagged only implicitly, which works well with name-injective labels. -/
@[ext (iff := false)] structure Env (α : Type) where
  /-- The label of the central vertex in the environment. -/
  self : α
  /-- Gives the peer label and peer port for each port of the central vertex. -/
  nbr : Port → α × Port

/-- Applies a function to the central and peer labels and keeps the peer ports. -/
@[expose]
def Env.map (f : α → β) (e : Env α) : Env β := ⟨f e.self, fun i => onDart f (e.nbr i)⟩

/-- Identifies an environment with the pair of its central
label and its port-indexed peer function. -/
@[expose]
def Env.equiv : Env α ≃ α × (Port → α × Port) where
  toFun e := (e.self, e.nbr)
  invFun p := ⟨p.1, p.2⟩

instance [Finite α] : Finite (Env α) := Finite.of_equiv _ Env.equiv.symm

theorem Env.card : Nat.card (Env α) = Nat.card α * (Nat.card α * 4)^4 := by
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_fun, Nat.card_prod, Nat.card_fin]

namespace Map

variable (G : Map V)

@[simp] theorem flip_flip (d : Dart V) : G.flip (G.flip d) = d := G.involutive d

/-- Records `L v` and the label and port of the flipped dart at each port of `v`. -/
@[expose]
def env (L : V → α) (v : V) : Env α := ⟨L v, fun i => onDart L (G.flip (v, i))⟩

/-- Relates `x` to `y` when the flip of some dart at `x` has vertex `y`. -/
@[expose]
def Adj (x y : V) := ∃ i, (G.flip (x, i)).1 = y

/-- Relates vertices joined by a finite chain of adjacencies, including a chain of length zero. -/
def Reach := Relation.ReflTransGen G.Adj

/-- Asserts that each vertex can reach every vertex, allowing an empty vertex type. -/
@[expose]
def Preconn := ∀ x y, G.Reach x y

theorem adj_flip (d : Dart V) : G.Adj d.1 (G.flip d).1 := ⟨d.2, rfl⟩

variable {G} {x y z : V}

theorem Adj.reach (h : G.Adj x y) : G.Reach x y := .tail .refl h

theorem reach_flip (G : Map V) (d : Dart V) : G.Reach d.1 (G.flip d).1 := (G.adj_flip d).reach

theorem Adj.symm (h : G.Adj x y) : G.Adj y x := by
  rcases h with ⟨i, rfl⟩
  simpa using G.adj_flip (G.flip (x, i))

@[refl, simp] theorem Reach.refl (x : V) : G.Reach x x := Relation.ReflTransGen.refl

theorem Reach.trans (h : G.Reach x y) (h' : G.Reach y z) : G.Reach x z :=
  Relation.ReflTransGen.trans h h'

theorem Reach.induct (h : G.Reach x y) {P : V → Prop} (base : P x)
    (step : ∀ (v : V) (i : Port), P v → P (G.flip (v, i)).1) : P y := by
  induction h with
  | refl => exact base
  | tail _ s ih =>
    rcases s with ⟨i, rfl⟩
    exact step _ i ih

theorem Reach.symm (h : G.Reach x y) : G.Reach y x :=
  h.induct (P := (G.Reach · x)) (.refl _) fun v i hv => (G.adj_flip (v, i)).symm.reach.trans hv

theorem Reach.map (h : G.Reach x y) {H : Map W} (f : V → W)
    (he : ∀ d, H.Reach (f d.1) (f (G.flip d).1)) :
    H.Reach (f x) (f y) :=
  h.induct (P := fun y => H.Reach (f x) (f y)) (.refl _) fun v i hv => hv.trans (he (v, i))

theorem Reach.const (h : G.Reach x y) (f : V → α)
    (hc : ∀ d, f d.1 = f (G.flip d).1) : f x = f y :=
  h.induct (P := fun y => f x = f y) rfl fun v i hv => hv.trans (hc (v, i))

/-- Restricts the map to vertices satisfying `p` and turns
each port that leads outside into a stub. -/
def induce (G : Map V) (p : V → Prop) : Map (Subtype p) := by
  classical
  let f : Dart (Subtype p) → Dart (Subtype p) :=
    fun d => if h : p (G.flip (d.1, d.2)).1 then
      (⟨(G.flip (d.1, d.2)).1, h⟩, (G.flip (d.1, d.2)).2)
    else d
  refine ⟨f, fun d => ?_⟩
  rcases d with ⟨⟨x, hx⟩, i⟩
  by_cases h : p (G.flip (x, i)).1 <;> simp [f, h, hx]

theorem induce_flip_of_pos (G : Map V) (p : V → Prop) (d : Dart (Subtype p))
    (h : p (G.flip (d.1, d.2)).1) :
    (G.induce p).flip d = (⟨(G.flip (d.1, d.2)).1, h⟩, (G.flip (d.1, d.2)).2) := by
  simp [induce, h]

theorem induce_flip_of_neg (G : Map V) (p : V → Prop) (d : Dart (Subtype p))
    (h : ¬p (G.flip (d.1, d.2)).1) :
    (G.induce p).flip d = d := by
  simp [induce, h]

/-- Asserts that every fiber of `p` is preconnected in its induced map, allowing empty fibers. -/
@[expose]
def Part (G : Map V) (p : V → I) : Prop :=
  ∀ i, (G.induce (p · = i)).Preconn

/-- Transports the dart involution along a vertex equivalence while keeping the port numbers. -/
@[expose]
def rename (G : Map V) (e : V ≃ W) : Map W where
  flip d := onDart e (G.flip (e.symm d.1, d.2))
  involutive := fun d => by simp [onDart]

theorem rename_flip (G : Map V) (e : V ≃ W) (d : Dart W) :
    (G.rename e).flip d = onDart e (G.flip (e.symm d.1, d.2)) := rfl

theorem rename_flip_apply (G : Map V) (e : V ≃ W) (d : Dart V) :
    (G.rename e).flip (e d.1, d.2) = onDart e (G.flip d) := by simp [rename_flip]

theorem Preconn.rename (h : G.Preconn) (e : V ≃ W) : (G.rename e).Preconn := by
  intro x y
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  apply (h x y).map e
  intro d
  simpa [rename_flip, onDart] using (G.rename e).reach_flip (e d.1, d.2)

end Map
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
