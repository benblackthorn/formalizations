module

public import RFT41OrdinaryDecompose

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

variable {A : Type u} [TopologicalSpace A] (s t : Set A)

variable (n : ℕ)

theorem legs_joint {M : ModuleCat.{u} ℚ} {f g : (glued s t).X n ⟶ M}
    (ha : (legS s t).f n ≫ f = (legS s t).f n ≫ g)
    (hb : (legT s t).f n ≫ f = (legT s t).f n ≫ g) : f = g := by
  rw [← cancel_epi ((cokernel.π (fromCommon s t)).f n)]
  apply HomologicalComplex.biprodX_ext_from (K := chains s) (L := chains t)
  · rw [← Category.assoc, ← Category.assoc]
    exact ha
  · rw [← Category.assoc, ← Category.assoc]
    exact hb

/-- A retraction in each degree. It need not commute with boundaries. -/
theorem degree_retraction :
    ∃ r : (chains (s ∪ t)).X n ⟶ (glued s t).X n,
      (comparison s t).f n ≫ r = 𝟙 _ := by
  let v := fun z => (factor_cell s t n z).choose
  have hv := fun z => (factor_cell s t n z).choose_spec
  refine ⟨foldCell n v, ?_⟩
  apply legs_joint s t n
  · rw [Category.comp_id, ← Category.assoc, ← HomologicalComplex.comp_f, legS_post]
    apply cell_ext (X := TopCat.of s) (n := n)
    intro a
    rw [← Category.assoc, incC, cell_post, cell_fold]
    exact ((hv _).1 a rfl).symm
  · rw [Category.comp_id, ← Category.assoc, ← HomologicalComplex.comp_f, legT_post]
    apply cell_ext (X := TopCat.of t) (n := n)
    intro b
    rw [← Category.assoc, incC, cell_post, cell_fold]
    exact ((hv _).2 b rfl).symm

theorem comparison_mono : Mono (comparison s t) := by
  apply HomologicalComplex.mono_of_mono_f
  intro q
  obtain ⟨r, hr⟩ := degree_retraction s t q
  exact mono_of_mono_fac hr

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
