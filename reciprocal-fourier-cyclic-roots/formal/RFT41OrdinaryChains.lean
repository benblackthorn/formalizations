module

public import RFT41OrdinaryMayer
public import Mathlib.Topology.Category.TopCat.EpiMono

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology
open scoped Classical

universe u

/-- Chain complexes of rational modules indexed by natural degrees. -/
abbrev QComplex := ChainComplex (ModuleCat.{u} ℚ) ℕ

/-- Singular chain functor with rational coefficients. -/
noncomputable abbrev chainQ : TopCat.{u} ⥤ QComplex.{u} :=
  (singularChainComplexFunctor.{u} (ModuleCat.{u} ℚ)).obj coeffQ.{u}

/-- Underlying linear map of the induced map on homology. -/
noncomputable abbrev hlin {K L : QComplex.{u}} (f : K ⟶ L) (q : ℕ) :
    K.homology q →ₗ[ℚ] L.homology q := (homologyMap f q).hom

variable {A : Type u} [TopologicalSpace A] {s t v : Set A}

/-- Continuous inclusion determined by a subset relation. -/
abbrev topInc (h : s ⊆ t) : TopCat.of s ⟶ TopCat.of t :=
  TopCat.ofHom (⟨Set.inclusion h, continuous_inclusion h⟩ : ContinuousMap ↥s ↥t)

/-- Rational singular chain complex of the specified space. -/
noncomputable abbrev chains (p : Set A) : QComplex.{u} :=
  chainQ.obj (TopCat.of p)

/-- Chain map induced by inclusion of subspaces. -/
noncomputable abbrev incC (h : s ⊆ t) : chains s ⟶ chains t :=
  chainQ.map (topInc h)

theorem incC_trans (h : s ⊆ t) (k : t ⊆ v) :
    incC h ≫ incC k = incC (Set.Subset.trans h k) :=
  (chainQ.map_comp (topInc h) (topInc k)).symm

theorem mono_incC (h : s ⊆ t) : Mono (incC h) := by
  let : Mono (topInc h) := (TopCat.mono_iff_injective _).mpr (Set.inclusion_injective h)
  change Mono (chainQ.map (topInc h))
  infer_instance

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
