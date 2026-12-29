module

public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import RFT41OrdinaryChains

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Classical

universe u

variable {A : Type u} [TopologicalSpace A] (s t : Set A)

/-- Signed inclusion of the overlap into the direct sum of chain complexes. -/
noncomputable abbrev fromCommon :
    chains (s ∩ t) ⟶ (chains s ⊞ chains t) :=
  biprod.lift (incC Set.inter_subset_left) (-(incC Set.inter_subset_right))

/-- Map from the direct sum to chains of the union by the two inclusions. -/
noncomputable abbrev intoUnion :
    (chains s ⊞ chains t) ⟶ chains (s ∪ t) :=
  biprod.desc (incC Set.subset_union_left) (incC Set.subset_union_right)

theorem common_mono : Mono (fromCommon s t) := by
  let := mono_incC (Set.inter_subset_left : s ∩ t ⊆ s)
  exact biprod.mono_lift_of_mono_left _ _

theorem common_zero : fromCommon s t ≫ intoUnion s t = 0 := by
  rw [fromCommon, intoUnion, biprod.lift_desc, Preadditive.neg_comp,
    incC_trans, incC_trans, add_neg_cancel]

/-- The chain pushout: identify the two copies of each common simplex. -/
noncomputable abbrev glued : QComplex.{u} := cokernel (fromCommon s t)

/-- Map from the cokernel of the overlap inclusion to chains of the union. -/
noncomputable abbrev comparison : glued s t ⟶ chains (s ∪ t) :=
  cokernel.desc (fromCommon s t) (intoUnion s t) (common_zero s t)

theorem comparison_fac :
    cokernel.π (fromCommon s t) ≫ comparison s t = intoUnion s t :=
  cokernel.π_desc _ _ _

theorem glued_short : (ShortComplex.cokernelSequence (fromCommon s t)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
    (common_mono s t) (by infer_instance)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
