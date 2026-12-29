module

public import RFT41OrdinarySingular
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Classical

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem homotopy_q {A B : TopCat.{u}} {f g : A ⟶ B} (h : TopCat.Homotopy f g) (q : ℕ) :
    (rational q).map f = (rational q).map g :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor h coeffQ.{u} q

/-- Isomorphism on rational homology induced by a homeomorphism. -/
noncomputable def groupEquiv (e : ContinuousMap.HomotopyEquiv X Y) (q : ℕ) :
    groupQ X q ≅ groupQ Y q where
  hom := (rational q).map (TopCat.ofHom e.toFun)
  inv := (rational q).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp]
    obtain ⟨h⟩ := e.left_inv
    exact (homotopy_q (f := TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun)
      (g := 𝟙 (TopCat.of X)) h q).trans ((rational q).map_id _)
  inv_hom_id := by
    rw [← Functor.map_comp]
    obtain ⟨h⟩ := e.right_inv
    exact (homotopy_q (f := TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun)
      (g := 𝟙 (TopCat.of Y)) h q).trans ((rational q).map_id _)

theorem via_equiv (e : ContinuousMap.HomotopyEquiv X Y) (hy : Tame Y) :
    Tame X ∧ ordChi X = ordChi Y := by
  obtain ⟨hf, m, hm⟩ := hy
  have hn : ∀ q, m ≤ q → Subsingleton (groupQ X q) := by
    intro q hq
    let := hm q hq
    exact ⟨fun _ _ => (groupEquiv e q).toLinearEquiv.injective (Subsingleton.elim _ _)⟩
  constructor
  · refine ⟨fun q => ?_, m, hn⟩
    let := hf q
    let g := (groupEquiv e q).toLinearEquiv
    exact FiniteDimensional.of_injective g.toLinearMap g.injective
  · rw [chi_sum X m hn, chi_sum Y m hm]
    apply Finset.sum_congr rfl
    intro q _
    rw [betti, betti, (groupEquiv e q).toLinearEquiv.finrank_eq]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
