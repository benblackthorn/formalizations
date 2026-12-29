module

public import RFSVTubeProjection
public import RFSVTubeDimension
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.GoingUp

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube

variable {A ι : Type*} [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.FiniteType ℂ A]
  [Fintype ι]

/-- A finite-type complex domain carrying a Euclidean-isolated character is
already a point. No radicality assumption on an ambient system is needed. -/
theorem isolated_domain (χ₀ : A →ₐ[ℂ] ℂ) (x : ι → A) (O : Set (ι → ℂ)) (ho : IsOpen O)
    (hp : (fun i => χ₀ (x i)) ∈ O)
    (hi : ∀ χ : A →ₐ[ℂ] ℂ, (fun i => χ (x i)) ∈ O → χ = χ₀) :
    RingHom.ker χ₀.toRingHom = ⊥ := by
  obtain ⟨n, g, hg, hi'⟩ := exists_integral_inj_algHom_of_fg ℂ A
  let B := MvPolynomial (Fin n) ℂ
  let : Algebra B A := g.toRingHom.toAlgebra
  let : IsScalarTower ℂ B A := IsScalarTower.of_algebraMap_eq (fun c => (g.commutes c).symm)
  let : Algebra.IsIntegral B A := ⟨hi'⟩
  let : Module.IsTorsionFree B A :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  let : IsEmpty (Fin n) := empty_base (project_realizes (Fin n) (A := A)) χ₀ x O ho hp hi
  have hk : (RingHom.ker χ₀.toRingHom).under B = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin n) f
    change χ₀ (g (MvPolynomial.C c)) = 0 at hf
    rw [← MvPolynomial.algebraMap_eq, g.commutes, χ₀.commutes,
      Algebra.algebraMap_self_apply] at hf
    rw [Ideal.mem_bot, hf, map_zero]
  exact Ideal.eq_bot_of_under_eq_bot hk

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube
