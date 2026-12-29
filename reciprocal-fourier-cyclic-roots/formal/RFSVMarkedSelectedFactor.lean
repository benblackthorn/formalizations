module

public import RFSVMarkedTrace
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.RingTheory.Finiteness.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {A C : Type*} [CommRing A] [Algebra ℂ A] [CommRing C] [Algebra ℂ C]

/-- A multiplicative splitting and two unit tests select an entire Artin summand.
No reducedness or simultaneous diagonalization is used. -/
theorem trace_of_selected_factor (μ : E →L[ℂ] E →L[ℂ] E)
    (φ : E ≃ₗ[ℂ] A × C) (hmul : ∀ x y, φ (μ x y) = φ x * φ y)
    (c : E) (hc : μ c c = c) (hon : IsUnit (φ c).1) (hoff : IsUnit (1 - (φ c).2)) :
    Module.Finite ℂ A ∧
      LinearMap.trace ℂ E (μ c).toLinearMap = (Module.finrank ℂ A : ℂ) := by
  have hid : φ c * φ c = φ c := (hmul c c).symm.trans (congrArg φ hc)
  have h₁ : (φ c).1 = 1 := hon.mul_eq_left.mp (congrArg Prod.fst hid)
  have h₂ : (φ c).2 = 0 := by
    have hs : (φ c).2 * (φ c).2 = (φ c).2 := congrArg Prod.snd hid
    apply hoff.mul_left_cancel
    rw [sub_mul, one_mul, hs, sub_self, mul_zero]
  have act (x : E) : φ (μ c x) = ((φ x).1, 0) := by
    rw [hmul]
    exact Prod.ext (by change (φ c).1 * (φ x).1 = (φ x).1; rw [h₁, one_mul])
      (by change (φ c).2 * (φ x).2 = 0; rw [h₂, zero_mul])
  let ρ : E →ₗ[ℂ] A := (LinearMap.fst ℂ A C).comp φ.toLinearMap
  have hs : Function.Surjective ρ := by
    intro a
    refine ⟨φ.symm (a, 0), ?_⟩
    change (φ (φ.symm (a, 0))).1 = a
    rw [φ.apply_symm_apply]
  let : Module.Finite ℂ A := Module.Finite.of_surjective ρ hs
  refine ⟨inferInstance, trace_of_quotient (μ c) ρ hs ?_ ?_⟩
  · intro x
    have h := congrArg Prod.fst (act x)
    exact h
  · intro x hx
    change (φ x).1 = 0 at hx
    apply φ.injective
    exact (act x).trans ((congrArg (fun a : A => (a, (0 : C))) hx).trans (map_zero φ).symm)

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
