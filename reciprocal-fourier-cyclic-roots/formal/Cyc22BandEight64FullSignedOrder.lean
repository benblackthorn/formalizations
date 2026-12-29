module

public import Cyc22BandEight64FullSignedBank
public import Cyc22BandEight64NoHoleOrder26

public section

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

local notation "F₁₁" => ZMod 11

/-- Any substitution with constant coefficient one works. The ninth
exponential polynomial is used only when reading the individual rows. -/
theorem bank_order26 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11)
    (a b : Fin 8 → ℕ) (hz : (bank ξ a b).det = 0)
    (E : (ZMod 11)[X]) (origin : X ∣ E-1) :
    X^26 ∣ (bank E a b).det := by
  let D := (bank (X : ℤ[X]) a b).det
  let A := (aeval ξ : ℤ[X] →ₐ[ℤ] ℂ).toRingHom
  have ax : A X = ξ := aeval_X ξ
  have zero : aeval ξ D = 0 := by
    change A (bank (X : ℤ[X]) a b).det = 0
    rw [RingHom.map_det,bank_map,ax,hz]
  let f := mapRingHom (Int.castRingHom (ZMod 11))
  let g := compRingHom E
  obtain ⟨P,hp⟩ := integral_order26 hξ D (bank_order16 a b) zero
  have fx : f X = X := map_X _
  have gx : g X = E := X_comp
  have sub : (bank E a b).det = (E-1)^26 * g P := by
    change f (bank (X : ℤ[X]) a b).det = (X-1)^26 * P at hp
    rw [RingHom.map_det,bank_map,fx] at hp
    have mapped := congrArg g hp
    rw [RingHom.map_det,bank_map,gx,map_mul,map_pow,map_sub,gx,map_one] at mapped
    exact mapped
  obtain ⟨Y,hY⟩ := origin
  rw [sub,hY,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
