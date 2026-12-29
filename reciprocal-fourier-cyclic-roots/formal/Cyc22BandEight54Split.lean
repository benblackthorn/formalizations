module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Order

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open Polynomial
open scoped BigOperators

noncomputable section

local notation "F₁₁" => ZMod 11
local notation "R₉" => ZMod 99991

/-- Rejection only. A zero value modulo 99991 is never used to prove
singularity over the complex field. -/
theorem split99991_zero {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11)
    (a b : Fin 8 → ℕ) (hz : (bank ξ a b).det = 0) :
    (bank (88737 : R₉) a b).det = 0 := by
  let D := (bank (X : ℤ[X]) a b).det
  have read {R : Type} [CommRing R] (t : R) : aeval t D = (bank t a b).det := by
    let f := (aeval t : ℤ[X] →ₐ[ℤ] R).toRingHom
    change f (bank (X : ℤ[X]) a b).det = _
    rw [RingHom.map_det,bank_map,show f X = t from aeval_X t]
  have vanished : aeval ξ D = 0 := (read ξ).trans hz
  have dvd := minpoly.isIntegrallyClosed_dvd (hξ.isIntegral (by decide)) vanished
  rw [← cyclotomic_eq_minpoly hξ (by decide)] at dvd
  obtain ⟨S,hS⟩ := dvd
  have eq := congrArg (aeval (88737 : R₉) : ℤ[X] →ₐ[ℤ] R₉)
    (cyclotomic_prime_mul_X_sub_one ℤ 11)
  rw [map_mul,map_sub,aeval_X,map_one,map_sub,map_pow,aeval_X,map_one,
    show (88737 : R₉)^11-1 = 0 by decide] at eq
  have hu : ((88737 : R₉)-1)*45318 = 1 := by decide
  have phi := congrArg (fun y : R₉ => y*45318) eq
  rw [mul_assoc,hu,mul_one,zero_mul] at phi
  rw [← read,hS,map_mul,phi,zero_mul]

/-- Powers of the evaluation base at products of long row and column indices. -/
@[expose] def longWord (k : Fin 96) (x : F₁₁) (l : Fin 8) : R₉ :=
  88737^(x.val * columns k l)

/-- Signed powers of the evaluation base for a short row and the two column halves. -/
@[expose] def shortWord (k : Fin 96) (s : Fin 2) (i : Fin 3) (l : Fin 8) : R₉ :=
  if l.val < 4 then 88737^((shortValues s) i * columns k l)
  else -(88737^((shortValues s) i * columns k l))

private theorem reduced_pow (a b : ℕ) :
    (88737 : R₉) ^ (a*b) = 88737^((a : F₁₁).val*b) := by
  have h : (88737 : R₉)^a = 88737^(a%11) := by
    calc
      _ = (88737 : R₉)^(a%11+11*(a/11)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul (88737 : R₉) 11,
        show (88737 : R₉)^11 = 1 by decide,one_pow,mul_one]
  rw [ZMod.val_natCast,pow_mul,pow_mul,h]

theorem bank_long (r : Fin 462) (k : Fin 96) (s : Fin 2) (i : Fin 5) (l : Fin 8) :
    bank (88737 : R₉) (rows s r) (columns k) (i.castAdd 3) l =
      longWord k (longValues r i : F₁₁) l := by
  have hi : (i.castAdd 3).val < 5 ∨ l.val < 4 := Or.inl i.isLt
  rw [bank,ite_eq_left hi,rows,Fin.addCases_left,longWord]
  exact reduced_pow _ _

theorem bank_short (r : Fin 462) (k : Fin 96) (s : Fin 2) (i : Fin 3) (l : Fin 8) :
    bank (88737 : R₉) (rows s r) (columns k) (Fin.natAdd 5 i) l =
      shortWord k s i l := by
  have hi : ¬ (Fin.natAdd 5 i).val < 5 := Nat.not_lt.mpr (Nat.le_add_right _ _)
  simp only [bank,rows,Fin.addCases_right,shortWord,hi,false_or]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
