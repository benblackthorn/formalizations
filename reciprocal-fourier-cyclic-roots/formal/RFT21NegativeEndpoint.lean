module

public import RFT21NegativePoint
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Range

public section

/- The last quantified clause of the actual Face statement.
   Each original time generator has a monic equation; take the
   range of the product of their finite root sets. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open BoundaryFibre
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem negative_finite :
    ∀ r : ℝ, (0 < r ∧ ((Fintype.card G : ℝ) - 1) * r ≤ Fintype.card G) →
      finiteFibre (fun (χ : AddChar G ℂ) g => χ g) (fun χ g => χ (-g)) (negativePowers G r) 0 := by
  intro r h
  let : Module.Finite ℂ (Graph G r) := graph_finite G h
  refine ⟨graph_finite G h,?_⟩
  change (fibre (forward G) (backward G) (negativePowers G r) 0).Finite
  have integral (g : G) : ∃ p : Polynomial ℂ,
      p.Monic ∧ Polynomial.aeval (source G r g) p = 0 := by
    have hi : IsIntegral ℂ (source G r g) := by
      apply isIntegral_of_noetherian
      infer_instance
    exact hi
  let P (g : G) := Classical.choose (integral g)
  have root (g : G) : Polynomial.aeval (source G r g) (P g) = 0 :=
    (Classical.choose_spec (integral g)).2
  have nz (g : G) : P g ≠ 0 := by
    intro e
    have mon : (P g).leadingCoeff = 1 := (Classical.choose_spec (integral g)).1
    rw [e] at mon
    simp at mon
  let U (g : G) := (P g).roots.toFinset
  let decode : ((g : G) → ↥(U g)) → G → ℂ := fun v g => (v g).val
  refine (Set.finite_range decode).subset ?_
  intro x hx
  have belongs (g : G) : x g ∈ U g := by
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (nz g)).mpr
    have eq := Polynomial.aeval_algHom_apply (pointEval G hx) (source G r g) (P g)
    rw [point_source,root,map_zero] at eq
    exact eq
  exact ⟨fun g => ⟨x g,belongs g⟩,rfl⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
