module

public import Cyc22BandSevenMajorityFiveBank
public import Cyc22BandEight64NoHoleOrder26
public import Cyc22BandEight64NoHoleEqualMeanRankUpper

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open Polynomial
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (phi11_mod11_exact phase_nat_mod)

variable {R : Type*} [CommRing R]

/-- Node displacements from one at the five major exponents. -/
@[expose] def longNodes (t : R) (a : Fin 7 → ℕ) (i : Fin 5) : R :=
  t ^ (a (i.castAdd 2)) - 1

/-- Node displacements from one at the two minor exponents. -/
@[expose] def shortNodes (t : R) (a : Fin 7 → ℕ) (i : Fin 2) : R :=
  t ^ (a (Fin.natAdd 5 i)) - 1

/-- The determinant of this matrix is the integral quotient by
the two within-layer Vandermondes, not a quotient after reduction. -/
@[expose] def quotientBank (t : R) (a b : Fin 7 → ℕ) : Matrix (Fin 7) (Fin 7) R :=
  fun i j => Fin.addCases
    (fun r : Fin 5 => reduced (longNodes t a) (b j) r)
    (fun r : Fin 2 => if j.val < 4 then reduced (shortNodes t a) (b j) r
      else -reduced (shortNodes t a) (b j) r) i

theorem quotient_map {S : Type*} [CommRing S] (f : R →+* S) (t : R)
    (a b : Fin 7 → ℕ) :
    f.mapMatrix (quotientBank t a b) = quotientBank (f t) a b := by
  apply Matrix.ext
  intro i j
  change f (quotientBank t a b i j) = _
  refine Fin.addCases (m := 5) (n := 2) (fun r => ?_) (fun r => ?_) i
  · simp only [quotientBank,Fin.addCases_left,reduced_map,longNodes,map_sub,map_pow,map_one]
    rfl
  · by_cases hj : j.val < 4 <;>
      simp only [quotientBank,Fin.addCases_right,hj,ite_true,ite_false,map_neg,reduced_map,
        shortNodes,map_sub,map_pow,map_one] <;> rfl

theorem quotient_factor [Nontrivial R] (t : R) (a b : Fin 7 → ℕ) :
    (bank t a b).det =
      (Matrix.vandermonde (longNodes t a)).det *
      (Matrix.vandermonde (shortNodes t a)).det * (quotientBank t a b).det := by
  apply five_two_det
  · intro i j
    have pos : (i.castAdd 2).val < 5 ∨ j.val < 4 := Or.inl i.isLt
    simp only [bank,ite_eq_left pos,quotientBank,Fin.addCases_left,Matrix.vandermonde_apply]
    rw [reduced_eval,longNodes,sub_add_cancel,pow_mul]
  · intro i j
    have hi : ¬ (Fin.natAdd 5 i).val < 5 := Nat.not_lt.mpr (Nat.le_add_right 5 i.val)
    by_cases hj : j.val < 4
    · simp only [bank,ite_eq_left (Or.inr hj : (Fin.natAdd 5 i).val < 5 ∨ j.val < 4),
        quotientBank,Fin.addCases_right,ite_eq_left hj,Matrix.vandermonde_apply]
      rw [reduced_eval,shortNodes,sub_add_cancel,pow_mul]
    · simp only [bank,ite_eq_right (not_or.mpr ⟨hi,hj⟩),quotientBank,Fin.addCases_right,
        ite_eq_right hj,Matrix.vandermonde_apply,mul_neg,Finset.sum_neg_distrib]
      rw [reduced_eval,shortNodes,sub_add_cancel,pow_mul]

private theorem shifted_inj {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11)
    {n : ℕ} {z : Fin n → ℕ} (hz : Function.Injective (fun i => (z i : F₁₁))) :
    Function.Injective (fun i => ξ^(z i)-1) := by
  intro i j e
  have he : ξ^(z i) = ξ^(z j) := by
    simpa only [sub_add_cancel] using congrArg (fun u : ℂ => u+1) e
  apply hz
  apply ZMod.val_injective 11
  apply hξ.pow_inj (z i : F₁₁).val_lt (z j : F₁₁).val_lt
  rw [phase_nat_mod hξ.pow_eq_one,phase_nat_mod hξ.pow_eq_one,he]

theorem confluent {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) (a b : Fin 7 → ℕ)
    (hx : Function.Injective (fun i : Fin 5 => (a (i.castAdd 2) : F₁₁)))
    (hy : Function.Injective (fun i : Fin 2 => (a (Fin.natAdd 5 i) : F₁₁)))
    (hz : (bank ξ a b).det = 0) :
    (quotientBank (1 : F₁₁) a b).det = 0 := by
  have hl : Function.Injective (longNodes ξ a) :=
    shifted_inj hξ (z := fun i : Fin 5 => a (i.castAdd 2)) hx
  have hs : Function.Injective (shortNodes ξ a) :=
    shifted_inj hξ (z := fun i : Fin 2 => a (Fin.natAdd 5 i)) hy
  rw [quotient_factor] at hz
  have zero := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr hl) (Matrix.det_vandermonde_ne_zero_iff.mpr hs))
  let D := (quotientBank (X : ℤ[X]) a b).det
  have atRoot : aeval ξ D = 0 := by
    let f := (aeval ξ : ℤ[X] →ₐ[ℤ] ℂ).toRingHom
    change f (quotientBank (X : ℤ[X]) a b).det = 0
    rw [RingHom.map_det,quotient_map,show f X = ξ from aeval_X ξ,zero]
  have dvd := minpoly.isIntegrallyClosed_dvd (hξ.isIntegral (by decide)) atRoot
  rw [← cyclotomic_eq_minpoly hξ (by decide)] at dvd
  obtain ⟨Q,hQ⟩ := dvd
  let m := mapRingHom (Int.castRingHom F₁₁)
  let g := (evalRingHom (1 : F₁₁)).comp m
  have gx : g X = 1 := by
    change (m X).eval 1 = 1
    rw [show m X = X from map_X _,eval_X]
  have gp : g (cyclotomic 11 ℤ) = 0 := by
    change (m (cyclotomic 11 ℤ)).eval 1 = 0
    rw [show m (cyclotomic 11 ℤ) = (X-1)^10 from
      (map_cyclotomic 11 (Int.castRingHom F₁₁)).trans phi11_mod11_exact]
    simp
  have read : g D = 0 := by rw [hQ,map_mul,gp,zero_mul]
  change g (quotientBank (X : ℤ[X]) a b).det = 0 at read
  rwa [RingHom.map_det,quotient_map,gx] at read

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
