module

public import RFT41OrdinarySingular
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Topology.Constructions

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory
open scoped Classical

universe u

variable {A : Type u} [TopologicalSpace A] (s t : Set A)

/-- The inclusion of the actual subsets, on the actual singular groups. -/
noncomputable abbrev incQ (h : s ⊆ t) (q : ℕ) : groupQ s q →ₗ[ℚ] groupQ t q :=
  ((rational q).map (TopCat.ofHom (⟨Set.inclusion h, continuous_inclusion h⟩ :
    ContinuousMap ↥s ↥t))).hom

/-- Signed pair of homology inclusions from the intersection. -/
noncomputable abbrev wedgeQ (q : ℕ) :
    groupQ (s ∩ t : Set A) q →ₗ[ℚ] groupQ s q × groupQ t q :=
  (incQ _ s Set.inter_subset_left q).prod (-(incQ _ t Set.inter_subset_right q))

/-- Sum of the two homology maps into the union. -/
noncomputable abbrev mergeQ (q : ℕ) :
    groupQ s q × groupQ t q →ₗ[ℚ] groupQ (s ∪ t : Set A) q :=
  (incQ s _ Set.subset_union_left q).coprod (incQ t _ Set.subset_union_right q)

/-- The ordinary, unreduced binary Mayer–Vietoris sequence. No finite
rank, support or Euler-characteristic assertion is part of this input. -/
structure Connection where
  /-- Connecting maps from homology of the union to that of the intersection. -/
  back : ∀ q, groupQ (s ∪ t : Set A) (q + 1) →ₗ[ℚ] groupQ (s ∩ t : Set A) q
  middle : ∀ q, LinearMap.ker (mergeQ s t q) = LinearMap.range (wedgeQ s t q)
  overlap : ∀ q, LinearMap.range (back q) = LinearMap.ker (wedgeQ s t q)
  whole : ∀ q, LinearMap.ker (back q) = LinearMap.range (mergeQ s t (q + 1))
  last : Function.Surjective (mergeQ s t 0)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
