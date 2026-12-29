module

public import RFSVTubeExtension
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness

open MvPolynomial
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel

variable {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

/-- Every element has uniformly bounded values under complex algebra maps. -/
abbrev BoundedReadings (A : Type*) [CommRing A] [Algebra ℂ A] : Prop :=
  ∀ a : A, ∃ M : ℝ, ∀ φ : A →ₐ[ℂ] ℂ, ‖φ a‖ ≤ M

/-- Every value of each normalization variable occurs, by lying over
its evaluation ideal. No generic degree or reducedness is assumed. -/
theorem arbitrary_value {s : ℕ} (g : MvPolynomial (Fin s) ℂ →ₐ[ℂ] A)
    (hi : Function.Injective g) (hf : g.Finite) (i : Fin s) (t : ℂ) :
    ∃ φ : A →ₐ[ℂ] ℂ, φ (g (X i)) = t := by
  have hk : RingHom.ker g.toRingHom ≤ RingHom.ker (eval (fun _ : Fin s => t)) := by
    rw [(RingHom.injective_iff_ker_eq_bot g.toRingHom).mp hi]
    exact bot_le
  have hfi : g.toRingHom.Finite := hf
  have hint := hfi.to_isIntegral
  obtain ⟨φ, hφ⟩ := Tube.extend_values g.toRingHom hint _ hk C
    (fun a => g.commutes a) (fun a => eval_C a)
  exact ⟨φ, (hφ (X i)).trans (eval_X i)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness
