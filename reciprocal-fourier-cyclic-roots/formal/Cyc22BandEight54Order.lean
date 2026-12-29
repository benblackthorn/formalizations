module

public import Cyc22BandEight54Bank
public import Cyc22BandEight64NoHoleOrder26

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open Polynomial
open scoped BigOperators
open NoHole64

noncomputable section

/-- Extract the thirteen powers in the integer polynomial ring first.
The primitive zero is still a zero of the integer quotient, so reduction
at eleven gives ten additional powers rather than ten in total. -/
theorem integral_order23 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11)
    (D : ℤ[X]) (h13 : (X-1)^13 ∣ D) (hz : aeval ξ D = 0) :
    (X-1)^23 ∣ (mapRingHom (Int.castRingHom (ZMod 11))) D := by
  obtain ⟨R,hr⟩ := h13
  rw [hr,map_mul,map_pow,map_sub,aeval_X,map_one] at hz
  have hne : ξ-1 ≠ 0 := sub_ne_zero.mpr (hξ.ne_one (by decide))
  have rx : aeval ξ R = 0 := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hne)
  have dvd := minpoly.isIntegrallyClosed_dvd (hξ.isIntegral (by decide)) rx
  rw [← cyclotomic_eq_minpoly hξ (by decide)] at dvd
  obtain ⟨S,hs⟩ := dvd
  let f := mapRingHom (Int.castRingHom (ZMod 11))
  have fx : f X = X := map_X _
  have fp : f (cyclotomic 11 ℤ) = (X-1)^10 :=
    (map_cyclotomic 11 (Int.castRingHom (ZMod 11))).trans phi11_mod11_exact
  refine ⟨f S,?_⟩
  change f D = (X-1)^(13+10) * f S
  rw [hr,hs,map_mul,map_mul,map_pow,map_sub,map_one,fx,fp,pow_add,mul_assoc]

/-- Any substitution with constant coefficient one works. The ninth
exponential polynomial is used only when reading the individual rows. -/
theorem bank_order23 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11)
    (a b : Fin 8 → ℕ) (hz : (bank ξ a b).det = 0)
    (E : (ZMod 11)[X]) (origin : X ∣ E-1) :
    X^23 ∣ (bank E a b).det := by
  let D := (bank (X : ℤ[X]) a b).det
  let A := (aeval ξ : ℤ[X] →ₐ[ℤ] ℂ).toRingHom
  have ax : A X = ξ := aeval_X ξ
  have zero : aeval ξ D = 0 := by
    change A (bank (X : ℤ[X]) a b).det = 0
    rw [RingHom.map_det,bank_map,ax,hz]
  let f := mapRingHom (Int.castRingHom (ZMod 11))
  let g := compRingHom E
  obtain ⟨P,hp⟩ := integral_order23 hξ D (bank_order13 a b) zero
  have fx : f X = X := map_X _
  have gx : g X = E := X_comp
  have sub : (bank E a b).det = (E-1)^23 * g P := by
    change f (bank (X : ℤ[X]) a b).det = (X-1)^23 * P at hp
    rw [RingHom.map_det,bank_map,fx] at hp
    have mapped := congrArg g hp
    rw [RingHom.map_det,bank_map,gx,map_mul,map_pow,map_sub,gx,map_one] at mapped
    exact mapped
  obtain ⟨Y,hY⟩ := origin
  rw [sub,hY,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
