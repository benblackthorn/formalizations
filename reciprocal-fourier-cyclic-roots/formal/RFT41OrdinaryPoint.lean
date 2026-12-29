module

public import RFT41OrdinaryTransport
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.Topology.Homotopy.Contractible

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Classical

universe u

variable (X : Type u) [TopologicalSpace X]

theorem tiny_higher [Subsingleton X] (q : ℕ) (hq : q ≠ 0) :
    Subsingleton (groupQ X q) := by
  let : TotallyDisconnectedSpace X :=
    ⟨fun _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  exact ModuleCat.subsingleton_of_isZero
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} ℚ) q coeffQ.{u} (TopCat.of X) hq)

theorem empty_zero [IsEmpty X] : Subsingleton (groupQ X 0) := by
  let : TotallyDisconnectedSpace X :=
    ⟨fun _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  let e := singularHomologyFunctorZeroOfTotallyDisconnectedSpace
    (ModuleCat.{u} ℚ) coeffQ.{u} (TopCat.of X)
  have hz : IsZero (∐ fun _ : TopCat.of X => coeffQ.{u}) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Sigma.hom_ext
    intro x
    exact isEmptyElim (x : X)
  let := ModuleCat.subsingleton_of_isZero hz
  exact ⟨fun _ _ => e.toLinearEquiv.injective (Subsingleton.elim _ _)⟩

theorem empty_chi [IsEmpty X] : Tame X ∧ ordChi X = 0 := by
  have hz : ∀ q, 0 ≤ q → Subsingleton (groupQ X q) := by
    intro q _
    by_cases h : q = 0
    · subst q
      exact empty_zero X
    · exact tiny_higher X q h
  refine ⟨⟨fun q => ?_, 0, hz⟩, ?_⟩
  · let := hz q (Nat.zero_le q)
    exact singleton_finite _
  · rw [chi_sum X 0 hz]
    simp

theorem point_chi [Nonempty X] [Subsingleton X] : Tame X ∧ ordChi X = 1 := by
  let e : groupQ X 0 ≃ₗ[ℚ] ℚ :=
    (asIso ((TopCat.of X).singularHomology₀ε coeffQ.{u})).toLinearEquiv.trans
      (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ)
  have hz : ∀ q, 1 ≤ q → Subsingleton (groupQ X q) :=
    fun q hq => tiny_higher X q (Nat.ne_of_gt hq)
  refine ⟨⟨fun q => ?_, 1, hz⟩, ?_⟩
  · by_cases h : q = 0
    · subst q
      exact FiniteDimensional.of_injective e.toLinearMap e.injective
    · let := tiny_higher X q h
      exact singleton_finite _
  · rw [chi_sum X 1 hz, Finset.sum_range_one, betti, e.finrank_eq, CommSemiring.finrank_self]
    simp

theorem contract_chi [ContractibleSpace X] : Tame X ∧ ordChi X = 1 := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv X PUnit.{u + 1}
  obtain ⟨ht, hχ⟩ := point_chi PUnit.{u + 1}
  obtain ⟨ht', hχ'⟩ := via_equiv e ht
  exact ⟨ht', hχ'.trans hχ⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
