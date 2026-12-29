module

public import RFT41OrdinaryDefinitions

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Classical

universe u

variable (X : Type u) [TopologicalSpace X]

/-- Rational dimension of the homology group in the selected degree. -/
noncomputable abbrev betti (q : ℕ) : ℤ := finrank ℚ (groupQ X q)

theorem chi_sum (m : ℕ) (h : ∀ q, m ≤ q → Subsingleton (groupQ X q)) :
    ordChi X = ∑ q ∈ Finset.range m, (-1 : ℤ) ^ q * betti X q := by
  have hs : GradedObject.finrankSupport (groupQ X) ⊆ (Finset.range m : Set ℕ) := by
    apply (GradedObject.finrankSupport_subset_iff _ _).mpr
    intro q hq
    have hq' : m ≤ q := le_of_not_gt fun hlt => hq (Finset.mem_range.mpr hlt)
    let := h q hq'
    exact Module.finrank_zero_of_subsingleton
  rw [ordChi, GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset
    (ComplexShape.down ℕ) _ _ hs]
  apply Finset.sum_congr rfl
  intro q _
  change (((-1 : ℤˣ) ^ q : ℤˣ) : ℤ) * betti X q = _
  simp

theorem singleton_finite (V : Type u) [AddCommGroup V] [Module ℚ V] [Subsingleton V] :
    FiniteDimensional ℚ V :=
  FiniteDimensional.of_injective (0 : V →ₗ[ℚ] ℚ) fun _ _ _ => Subsingleton.elim _ _

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
