module

public import RFT21NegativeDescent
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Set.Finite.Range

public section

/- Finite span first, then stability under the original reciprocal
   generators. No module finiteness is assumed for the graph itself. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Exponents
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Exponents from zero through the number of labels for each form. -/
abbrev Box := Label G → Fin (Fintype.card (Label G) + 1)

/-- Monomial in the coordinate and forward Fourier forms at the specified exponents. -/
def sample (r : ℝ) (b : Box G) : Graph G r :=
  letters (forms G (source G r)) (fun i => (b i).val)

/-- Complex span of all monomials in the exponent box. -/
def boundedSpace (r : ℝ) : Submodule ℂ (Graph G r) :=
  Submodule.span ℂ (Set.range (sample G r))

omit [DecidableEq G] in
theorem box_finite (r : ℝ) : Module.Finite ℂ (boundedSpace G r) := by
  unfold boundedSpace
  apply Module.Finite.span_of_finite
  exact Set.finite_range (sample G r)

variable {r : ℝ}

theorem all_letters
    (h : 0 < r ∧ ((Fintype.card G : ℝ) - 1) * r ≤ Fintype.card G)
    (a : Label G → ℕ) : letters (forms G (source G r)) a ∈ boundedSpace G r := by
  refine reduce_letters G h (boundedSpace G r) ?_ a
  intro b hb
  let v : Box G := fun i => ⟨b i,Nat.lt_succ_of_le (hb i)⟩
  exact Submodule.subset_span (s := Set.range (sample G r)) ⟨v,rfl⟩

theorem one_in_box
    (h : 0 < r ∧ ((Fintype.card G : ℝ) - 1) * r ≤ Fintype.card G) :
    (1 : Graph G r) ∈ boundedSpace G r := by
  simpa [letters] using all_letters G h (fun _ => 0)

theorem source_stable
    (h : 0 < r ∧ ((Fintype.card G : ℝ) - 1) * r ≤ Fintype.card G)
    (g : G) (u : Graph G r) (hu : u ∈ boundedSpace G r) :
    source G r g * u ∈ boundedSpace G r := by
  unfold boundedSpace at hu
  refine Submodule.span_induction
    (p := fun v _ => source G r g * v ∈ boundedSpace G r) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨b,rfl⟩
    have a := all_letters G h (raiseAt (fun i => (b i).val) (.inl g))
    rw [letters_raise] at a
    rw [mul_comm]
    exact a
  · rw [mul_zero]
    exact (boundedSpace G r).zero_mem
  · intro x y _ _ hx hy
    rw [mul_add]
    exact (boundedSpace G r).add_mem hx hy
  · intro c x _ hx
    rw [mul_smul_comm]
    exact (boundedSpace G r).smul_mem c hx

theorem reciprocal_stable
    (h : 0 < r ∧ ((Fintype.card G : ℝ) - 1) * r ≤ Fintype.card G)
    (g : G) (u : Graph G r) (hu : u ∈ boundedSpace G r) :
    reciprocal G r g * u ∈ boundedSpace G r := by
  let W := boundedSpace G r
  let : Module.Finite ℂ W := box_finite G r
  let A : W →ₗ[ℂ] W :=
    { toFun := fun v => ⟨source G r g * v.val,source_stable G h g _ v.property⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        change source G r g * (v.val + w.val) = source G r g * v.val + source G r g * w.val
        rw [mul_add]
      map_smul' := by
        intro c v
        apply Subtype.ext
        change source G r g * (c • v.val) = c • (source G r g * v.val)
        rw [mul_smul_comm] }
  have left (v : W) : reciprocal G r g * (A v).val = v.val := by
    change reciprocal G r g * (source G r g * v.val) = v.val
    rw [← mul_assoc,mul_comm (reciprocal G r g) (source G r g),inverse_row,one_mul]
  have inj : Function.Injective A := by
    intro v w eq
    apply Subtype.ext
    exact (left v).symm.trans ((congrArg (fun t : W => reciprocal G r g * t.val) eq).trans (left w))
  have sur : Function.Surjective A := LinearMap.injective_iff_surjective.mp inj
  obtain ⟨v,hv⟩ := sur ⟨u,hu⟩
  have e := left v
  rw [hv] at e
  change reciprocal G r g * u = v.val at e
  rw [e]
  exact v.property

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
