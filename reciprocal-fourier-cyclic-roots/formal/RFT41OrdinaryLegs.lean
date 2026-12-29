module

public import RFT41OrdinaryCells

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

variable {A : Type u} [TopologicalSpace A] (s t : Set A)

theorem cancel_inc {X : TopCat.{u}} {p q : Set A} (i : p ⊆ q) (a b : X ⟶ TopCat.of p)
    (h : a ≫ topInc i = b ≫ topInc i) : a = b := by
  apply TopCat.ext
  intro z
  apply Subtype.ext
  exact congrArg (fun f : X ⟶ TopCat.of q => (f z).val) h

theorem both_inc {X : TopCat.{u}} (a : X ⟶ TopCat.of s) (b : X ⟶ TopCat.of t)
    (h : a ≫ topInc (Set.subset_union_left : s ⊆ s ∪ t) =
      b ≫ topInc Set.subset_union_right) :
    ∃ c : X ⟶ TopCat.of (s ∩ t : Set A),
      c ≫ topInc Set.inter_subset_left = a ∧ c ≫ topInc Set.inter_subset_right = b := by
  have hw : ∀ z, (a z).val = (b z).val :=
    fun z => congrArg (fun f : X ⟶ TopCat.of (s ∪ t : Set A) => (f z).val) h
  have hx : ∀ z, (a z).val ∈ s ∩ t := fun z =>
    ⟨(a z).property, (hw z).symm ▸ (b z).property⟩
  let c : X ⟶ TopCat.of (s ∩ t : Set A) := TopCat.ofHom
    (⟨fun z => ⟨(a z).val, hx z⟩,
      (continuous_subtypeVal.comp a.hom.continuous).subtype_mk hx⟩ :
        ContinuousMap X (s ∩ t : Set A))
  exact ⟨c, TopCat.ext fun z => Subtype.ext rfl, TopCat.ext fun z => Subtype.ext (hw z)⟩

/-- Map from the first chain complex into the cokernel of the overlap map. -/
noncomputable abbrev legS : chains s ⟶ glued s t :=
  biprod.inl ≫ cokernel.π (fromCommon s t)

/-- Map from the second chain complex into the cokernel of the overlap map. -/
noncomputable abbrev legT : chains t ⟶ glued s t :=
  biprod.inr ≫ cokernel.π (fromCommon s t)

theorem agree_legs {K L M N : QComplex.{u}} (a : K ⟶ L) (b : K ⟶ M)
    (e : L ⊞ M ⟶ N) (h : biprod.lift a (-b) ≫ e = 0) :
    a ≫ biprod.inl ≫ e = b ≫ biprod.inr ≫ e := by
  rw [biprod.lift_eq, add_comp, neg_comp, neg_comp, Category.assoc, Category.assoc] at h
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h)

theorem legs_agree :
    incC (Set.inter_subset_left : s ∩ t ⊆ s) ≫ legS s t =
      incC Set.inter_subset_right ≫ legT s t :=
  agree_legs _ _ _ (cokernel.condition (fromCommon s t))

theorem legS_post :
    legS s t ≫ comparison s t = incC (Set.subset_union_left : s ⊆ s ∪ t) := by
  rw [legS, Category.assoc, comparison_fac, intoUnion, biprod.inl_desc]

theorem legT_post :
    legT s t ≫ comparison s t = incC (Set.subset_union_right : t ⊆ s ∪ t) := by
  rw [legT, Category.assoc, comparison_fac, intoUnion, biprod.inr_desc]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
