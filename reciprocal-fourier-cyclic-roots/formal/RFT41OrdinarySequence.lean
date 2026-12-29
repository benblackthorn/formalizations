module

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.HomologySequence
public import RFT41OrdinaryTransfer
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Classical

universe u

variable {A : Type u} [TopologicalSpace A] (s t : Set A)

variable (D : ShortComplex (QComplex.{u})) (hD : D.ShortExact)

/-- The last surjection comes from degree-zero homology, not an augmented
or reduced sequence. There is no outgoing differential at zero. -/
theorem final_surjection (h : D.ShortExact) : Function.Surjective (hlin D.g 0) := by
  let : Epi D.g := h.epi_g
  have h₀ : ∀ j, ¬ (ComplexShape.down ℕ).Rel 0 j := by
    intro j
    change ¬ j + 1 = 0
    omega
  exact (ModuleCat.epi_iff_surjective _).mp
    (epi_homologyMap_of_epi_of_not_rel D.g 0 h₀)

variable (a : ∀ q : ℕ, D.X₁.homology q ≃ₗ[ℚ] groupQ (s ∩ t : Set A) q)
  (b : ∀ q : ℕ, D.X₂.homology q ≃ₗ[ℚ] groupQ s q × groupQ t q)
  (c : ∀ q : ℕ, D.X₃.homology q ≃ₗ[ℚ] groupQ (s ∪ t : Set A) q)

/-- Connecting homomorphism transported through the chosen identifications. -/
noncomputable abbrev link (q : ℕ) :
    groupQ (s ∪ t : Set A) (q + 1) →ₗ[ℚ] groupQ (s ∩ t : Set A) q :=
  (a q).toLinearMap.comp
    ((hD.δ (q + 1) q rfl).hom.comp (c (q + 1)).symm.toLinearMap)

theorem link_read (q : ℕ) (z : D.X₃.homology (q + 1)) :
    a q ((hD.δ (q + 1) q rfl).hom z) = link s t D hD a c q (c (q + 1) z) := by
  change _ = a q ((hD.δ (q + 1) q rfl).hom ((c (q + 1)).symm (c (q + 1) z)))
  rw [LinearEquiv.symm_apply_apply]

include hD in
theorem connection_of_short
    (hf : ∀ q x, b q (hlin D.f q x) = wedgeQ s t q (a q x))
    (hg : ∀ q y, c q (hlin D.g q y) = mergeQ s t q (b q y)) :
    Nonempty (Connection s t) := by
  refine ⟨⟨link s t D hD a c, ?_, ?_, ?_, ?_⟩⟩
  · intro q
    exact (move_exact (a q) (b q) (c q)
      (a := wedgeQ s t q) (b := mergeQ s t q)
      (hD.homology_exact₂ q).moduleCat_range_eq_ker (hf q) (hg q)).symm
  · intro q
    exact move_exact (c (q + 1)) (a q) (b q)
      (a := link s t D hD a c q) (b := wedgeQ s t q)
      (hD.homology_exact₁ (q + 1) q rfl).moduleCat_range_eq_ker
      (link_read s t D hD a c q) (hf q)
  · intro q
    exact (move_exact (b (q + 1)) (c (q + 1)) (a q)
      (a := mergeQ s t (q + 1)) (b := link s t D hD a c q)
      (hD.homology_exact₃ (q + 1) q rfl).moduleCat_range_eq_ker
      (hg (q + 1)) (link_read s t D hD a c q)).symm
  · exact move_onto (b 0) (c 0) (b := mergeQ s t 0) (final_surjection D hD) (hg 0)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
