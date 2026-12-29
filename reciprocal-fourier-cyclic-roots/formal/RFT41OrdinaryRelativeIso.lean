module

public import RFT41OrdinaryRelative

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

variable (D : ShortComplex (QComplex.{u})) (hD : D.ShortExact)

include hD in
theorem image_quasi (h : Fills D.f) : _root_.QuasiIso D.f := by
  have h₀ := fun n => (quotient_exact D hD h n).isZero_homology
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let : Mono (homologyMap D.f q) :=
    (hD.homology_exact₁ (q + 1) q rfl).mono_g ((h₀ (q + 1)).eq_of_src _ _)
  let : Epi (homologyMap D.f q) :=
    (hD.homology_exact₂ q).epi_f ((h₀ q).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

variable {A : Type u} [TopologicalSpace A] (s t : Set A)

theorem comparison_quasi (h : Fills (comparison s t)) :
    _root_.QuasiIso (comparison s t) := by
  have hS : (ShortComplex.cokernelSequence (comparison s t)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
      (comparison_mono s t) (by infer_instance)
  exact image_quasi _ hS h

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
