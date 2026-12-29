module

public import RFT41OrdinaryTelescope

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

/-- Coordinate diameter of one singular simplex, not of the sum's support. -/
abbrev ThinQ (d n : ℕ) (r : ℝ) (f : simplexQ.{u} n ⟶ simplexQ.{u} d) : Prop :=
  ∀ x y i, |coQ d (f x) i - coQ d (f y) i| ≤ r

/-- Rational span of simplex chains satisfying the given thinness bound. -/
noncomputable abbrev meshQ (d n : ℕ) (r : ℝ) : Submodule ℚ (cq (simplexQ.{u} d) n) :=
  Submodule.span ℚ {x | ∃ f : simplexQ.{u} n ⟶ simplexQ.{u} d,
    ThinQ d n r f ∧ atom n f = x}

variable (d n : ℕ) (r : ℝ)

theorem thin_atom (f : simplexQ.{u} n ⟶ simplexQ.{u} d) (hf : ThinQ d n r f) :
    atom n f ∈ meshQ d n r :=
  Submodule.subset_span ⟨f, hf, rfl⟩

theorem mesh_map {M : Type u} [AddCommGroup M] [Module ℚ M]
    (g : cq (simplexQ.{u} d) n →ₗ[ℚ] M) (N : Submodule ℚ M)
    (hg : ∀ f : simplexQ.{u} n ⟶ simplexQ.{u} d, ThinQ d n r f → g (atom n f) ∈ N)
    (x : cq (simplexQ.{u} d) n) (hx : x ∈ meshQ d n r) : g x ∈ N := by
  have h : meshQ d n r ≤ N.comap g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    exact hg f hf
  exact h hx

theorem thin_constant (k : ℕ) (hr : 0 ≤ r) (x : cq (simplexQ.{u} d) n) :
    act (station d k (k + 1)) n x ∈ meshQ d n r := by
  let f := station.{u} d k (k + 1)
  refine all_atoms (X := simplexQ d) (n := n) ((meshQ d n r).comap (act f n)) ?_ x
  intro z
  change act f n (atom n z) ∈ meshQ d n r
  rw [atom_act]
  apply thin_atom
  intro p q i
  change |coQ d (station d k (k + 1) (z p)) i -
    coQ d (station d k (k + 1) (z q)) i| ≤ r
  rw [station_last, station_last, sub_self, abs_zero]
  exact hr

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
