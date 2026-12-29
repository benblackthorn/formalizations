module

public import BHKarlssonFamily

import BHChartProjectionSolution
import BHKarlssonTangent
import BHKarlssonVelocity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

public section

noncomputable section

namespace BHKarlsson

open BHPrintedPair.P8 (base atFirst)
open BHChartProjection (tangent selected)

private def firstThree : Matrix (Fin 6) (Fin 6) ℝ →ₗ[ℝ] Point where
  toFun X i := X (selected i.castSucc).1 (selected i.castSucc).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem plane_unique {c : Bool} {X Y : Matrix (Fin 6) (Fin 6) ℝ}
    (hx : X ∈ atFirst Complex.ofRealHom base 0 ∧ Plane c X)
    (hy : Y ∈ atFirst Complex.ofRealHom base 0 ∧ Plane c Y)
    (equal : firstThree X = firstThree Y) : X = Y := by
  obtain ⟨e,read⟩ := BHChartProjection.answer.2.1
  let x : ↥tangent := ⟨X, (BHChartProjection.answer.1 _).mpr hx.1⟩
  let y : ↥tangent := ⟨Y, (BHChartProjection.answer.1 _).mpr hy.1⟩
  have same : e x = e y := by
    funext j
    rw [read, read]
    fin_cases j
    · exact congrFun equal 0
    · exact congrFun equal 1
    · exact congrFun equal 2
    · change X 1 4 = Y 1 4
      cases c
      · exact hx.2.trans hy.2.symm
      · exact hx.2.symm.trans ((show X 1 1 = Y 1 1 from congrFun equal 2).trans hy.2)
  exact congrArg Subtype.val (e.injective same)

private theorem fills_plane (c : Bool) (X : Matrix (Fin 6) (Fin 6) ℝ) :
    (∃ v, Velocity (family c) v X) ↔ X ∈ atFirst Complex.ofRealHom base 0 ∧ Plane c X := by
  have zero := family_zero c
  have ana := family_analytic c
  have mark := family_marked c
  have vel := angular_velocity zero ana mark
  have mem (v : Point) := velocity_tangent zero mark (vel v)
  let f := firstThree.comp (angular (family c))
  have inj : Function.Injective f := by
    intro v w he
    exact angular_injective zero ana mark (family_injective c)
      (plane_unique (mem v) (mem w) he)
  constructor
  · rintro ⟨v,h⟩
    exact velocity_tangent zero mark h
  · intro h
    obtain ⟨v,e⟩ := LinearMap.surjective_of_injective inj (firstThree X)
    exact ⟨v, plane_unique (mem v) h e ▸ vel v⟩

/-- In either marked order the real analytic immersion fills its whole tangent plane. -/
theorem chart (c : Bool) : Chart c (family c) :=
  ⟨family_zero c, family_analytic c, family_marked c, family_inverse c,
    family_injective c, fills_plane c⟩

end BHKarlsson
end
