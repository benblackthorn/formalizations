module

public import RFT21CapCoordinateInterface
import Mathlib.LinearAlgebra.Basis.VectorSpace

public section
noncomputable section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Readback
open Cap
open scoped BigOperators Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [AddCommGroup G] in
theorem realized (a : Test G →ₗ[ℂ] ℂ) :
    ∃ x : G → ℂ, ∀ f : Test G, f x = a f := by
  let x : G → ℂ := fun g => a (Cap.time G g)
  refine ⟨x,?_⟩
  intro f
  calc
    _ = f (∑ g, x g • Cap.pulse G g) := by rw [Cap.pulse_sum]
    _ = a (∑ g, f (Cap.pulse G g) • Cap.time G g) := by
      rw [map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
    _ = a f := by rw [Cap.reconstruction]

omit [AddCommGroup G] in
theorem apart (U : Submodule ℂ (Test G)) (f : Test G) (no : f ∉ U) :
    ∃ y : G → ℂ, (∀ g ∈ U, g y = 0) ∧ f y ≠ 0 := by
  obtain ⟨W,h⟩ := U.exists_isCompl
  let P : Test G →ₗ[ℂ] Test G := LinearMap.id - U.subtype.comp (U.projectionOnto W h)
  have kill (g : Test G) (m : g ∈ U) : P g = 0 := by
    change g - (U.projectionOnto W h (⟨g,m⟩ : U).val).val = 0
    rw [Submodule.projectionOnto_apply_left]
    exact sub_self _
  have nz : ∃ x, P f x ≠ 0 := by
    by_contra none
    have z : P f = 0 := LinearMap.ext fun x => Classical.byContradiction fun n => none ⟨x,n⟩
    change f - (U.projectionOnto W h f).val = 0 at z
    exact no ((sub_eq_zero.mp z).symm ▸ (U.projectionOnto W h f).property)
  obtain ⟨x,hx⟩ := nz
  obtain ⟨y,hy⟩ := realized G ((Module.Dual.eval ℂ (G → ℂ) x).comp P)
  refine ⟨y,?_,?_⟩
  · intro g hg
    rw [hy, LinearMap.comp_apply, kill g hg, map_zero]
  · rw [hy, LinearMap.comp_apply, Module.Dual.eval_apply]
    exact hx

end Readback
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
