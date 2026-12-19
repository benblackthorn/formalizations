module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Data for the planar wire bound

The relation at a site records equality of all indices held there.
A finite collection of wires has one label at each end of each edge.
The tensor is one if the labels on every edge agree and zero otherwise.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

/-- The local views of a global index, with separation and gluing. -/
structure Layout (S X : Type) where
  /-- Agreement of two assignments on the coordinates visible at a site. -/
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  separate : ∀ {x y}, (∀ s, rel s x y) → x = y
  glue : ∀ (_ : X) (f : S → X), ∃ x, ∀ s, rel s x (f s)

section
variable {S X Y I K : Type}

namespace Layout

variable (L : Layout S X)

/-- A function depending only on the site `s`. -/
@[expose]
def At (s : S) (f : X → K) : Prop :=
  ∀ x y, L.rel s x y → f x = f y

end Layout

/-- Tensor product on a pair of index sets, evaluated by multiplying entries. -/
@[expose]
def tmul [Mul K] (T : X → K) (U : Y → K) : X × Y → K :=
  fun p => T p.1 * U p.2

/-- Tensor product of a finite family, indexed by one assignment per factor. -/
@[expose]
def tpi [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) : (∀ i, A i) → K :=
  fun x => ∏ i, T i (x i)

/-- Tensor power with one independent index for each of the n factors. -/
abbrev tpow [CommMonoid K] (T : X → K) (n : ℕ) : (Fin n → X) → K :=
  tpi (fun _ => T)

open Classical

/-- Equality indicator for the two labels at the ends of a wire. -/
@[expose]
def wire (X K : Type) [Zero K] [One K] : X × X → K :=
  fun p => if p.1 = p.2 then 1 else 0

end

/-- The real Euclidean plane with two coordinates. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {S X : Type}

/-- Format size in bits. For empty (or infinite) types this defaults to 0. -/
@[expose]
def bits (X : Type) : ℝ := Real.logb (2 : ℕ) (Nat.card X)

/-- A finite family of directed wires with finite nonempty alphabets. -/
structure Wires (S : Type) where
  /-- The type of edges in this family. -/
  E : Type
  [finE : Fintype E]
  /-- The site holding the first label on an edge. -/
  src : E → S
  /-- The site holding the second label on an edge. -/
  dst : E → S
  /-- The type of labels carried by each edge. -/
  alphabet : E → Type
  [finA : ∀ i, Fintype (alphabet i)]
  [nonempty : ∀ i, Nonempty (alphabet i)]

attribute [instance] Wires.finE Wires.finA Wires.nonempty

namespace Wires

variable (W : Wires S)

/-- Assignments of a pair of endpoint labels to every wire. -/
abbrev Index := ∀ i, W.alphabet i × W.alphabet i

/-- Indicator that the two endpoint labels agree on each wire. -/
@[expose]
def tensor (K : Type) [CommSemiring K] : W.Index → K :=
  tpi fun i => wire (W.alphabet i) K

/-- Sum of edge lengths weighted by the base-two logarithms of alphabet sizes. -/
@[expose]
def cost [Dist S] : ℝ :=
  ∑ i, dist (W.src i) (W.dst i) * bits (W.alphabet i)

end Wires

end OAI.NumberTheory.Transcendence.Tensor
