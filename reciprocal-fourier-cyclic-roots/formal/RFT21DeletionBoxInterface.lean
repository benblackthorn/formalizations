module

public import RFT21DeletionReduceInterface
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Data.Set.Finite.Range

public section

/- Bounded products of the two original letter families. No use of
   injectivity implying surjectivity over a nonfield parameter ring. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion
open Exponents
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]

/-- Preimage of a submodule under multiplication by the chosen element. -/
@[expose] def boxLeftPre (W : Submodule A R) (u : R) : Submodule A R where
  carrier := {v | u * v ∈ W}
  zero_mem' := by
    change u * 0 ∈ W
    rw [mul_zero]
    exact W.zero_mem
  add_mem' := by
    intro v w hv hw
    change u * (v + w) ∈ W
    rw [mul_add]
    exact W.add_mem hv hw
  smul_mem' := by
    intro c v hv
    change u * (c • v) ∈ W
    rw [mul_smul_comm]
    exact W.smul_mem c hv

/-- Exponent vectors bounded by the size of the index set. -/
abbrev Grid (ι : Type) [Fintype ι] := ι → Fin (Fintype.card ι + 1)

/-- Product of bounded monomials in the primal and dual variables. -/
@[expose] def sample (x d : ι → R) (g : Grid ι × Grid ι) : R :=
  letters x (fun i => (g.1 i).val) * letters d (fun i => (g.2 i).val)

/-- Span over the base of the bounded products of monomials. -/
@[expose] def bounded (B : Type*) [CommRing B] [Algebra B R] (x d : ι → R) : Submodule B R :=
  Submodule.span B (Set.range (sample x d))

omit [DecidableEq ι] in
theorem box_finite (x d : ι → R) : Module.Finite A (bounded A x d) := by
  unfold bounded
  apply Module.Finite.span_of_finite
  exact Set.finite_range (sample x d)

variable [Algebra ℂ A] [Algebra ℂ R] [IsScalarTower ℂ A R]
variable {V : Submodule ℂ (ι → ℂ)} {o e : ι} {w : ι → A} {x d : ι → R}

theorem products (stage : Stage V o e w) (graph : Graph V o w x d)
    (a b : ι → ℕ) : letters x a * letters d b ∈ bounded A x d := by
  change letters d b ∈ boxLeftPre (bounded A x d) (letters x a)
  refine right_reduce stage graph _ ?_ b
  intro g hg
  change letters x a * letters d g ∈ bounded A x d
  rw [mul_comm]
  change letters x a ∈ boxLeftPre (bounded A x d) (letters d g)
  refine left_reduce stage graph _ ?_ a
  intro f hf
  change letters d g * letters x f ∈ bounded A x d
  rw [mul_comm]
  let l : Grid ι := fun i => ⟨f i,Nat.lt_succ_of_le (hf i)⟩
  let r : Grid ι := fun i => ⟨g i,Nat.lt_succ_of_le (hg i)⟩
  exact Submodule.subset_span (s := Set.range (sample x d)) ⟨(l,r),rfl⟩

theorem has_one (stage : Stage V o e w) (graph : Graph V o w x d) :
    (1 : R) ∈ bounded A x d := by
  simpa [letters] using products stage graph (fun _ => 0) (fun _ => 0)

theorem stable (stage : Stage V o e w) (graph : Graph V o w x d)
    (i : ι ⊕ ι) (u : R) (hu : u ∈ bounded A x d) :
    Sum.elim x d i * u ∈ bounded A x d := by
  unfold bounded at hu
  refine Submodule.span_induction
    (p := fun v _ => Sum.elim x d i * v ∈ bounded A x d) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨g,rfl⟩
    let a : ι → ℕ := fun j => (g.1 j).val
    let b : ι → ℕ := fun j => (g.2 j).val
    cases i with
    | inl j =>
      change x j * (letters x a * letters d b) ∈ bounded A x d
      rw [← mul_assoc,mul_comm (x j),← letters_raise]
      exact products stage graph _ _
    | inr j =>
      change d j * (letters x a * letters d b) ∈ bounded A x d
      rw [mul_comm (d j),mul_assoc,← letters_raise]
      exact products stage graph _ _
  · rw [mul_zero]
    exact (bounded A x d).zero_mem
  · intro a b _ _ ha hb
    rw [mul_add]
    exact (bounded A x d).add_mem ha hb
  · intro c a _ ha
    rw [mul_smul_comm]
    exact (bounded A x d).smul_mem c ha

end Deletion
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
