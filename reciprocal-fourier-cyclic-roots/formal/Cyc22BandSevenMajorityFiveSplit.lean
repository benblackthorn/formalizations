module

public import Cyc22BandSevenMajorityFiveAddress

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open Polynomial
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

local notation "L₃" => ZMod 30097

/-- Rejection only. A zero value modulo 30097 is never used to prove
singularity over the complex field. -/
theorem split30097_zero {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11)
    (a b : Fin 7 → ℕ) (hz : (bank ξ a b).det = 0) :
    (bank (24530 : L₃) a b).det = 0 := by
  let D := (bank (X : ℤ[X]) a b).det
  have read {R : Type} [CommRing R] (t : R) : aeval t D = (bank t a b).det := by
    let f := (aeval t : ℤ[X] →ₐ[ℤ] R).toRingHom
    change f (bank (X : ℤ[X]) a b).det = _
    rw [RingHom.map_det,bank_map,show f X = t from aeval_X t]
  have vanished : aeval ξ D = 0 := (read ξ).trans hz
  have dvd := minpoly.isIntegrallyClosed_dvd (hξ.isIntegral (by decide)) vanished
  rw [← cyclotomic_eq_minpoly hξ (by decide)] at dvd
  obtain ⟨S,hS⟩ := dvd
  have eq := congrArg (aeval (24530 : L₃) : ℤ[X] →ₐ[ℤ] L₃)
    (cyclotomic_prime_mul_X_sub_one ℤ 11)
  rw [map_mul,map_sub,aeval_X,map_one,map_sub,map_pow,aeval_X,map_one,
    show (24530 : L₃)^11-1 = 0 by decide] at eq
  have hu : ((24530 : L₃)-1)*5454 = 1 := by decide
  have phi := congrArg (fun y : L₃ => y*5454) eq
  rw [mul_assoc,hu,mul_one,zero_mul] at phi
  rw [← read,hS,map_mul,phi,zero_mul]

/-- Entry of the long word at the selected column as a power of 24530. -/
@[expose] def longWord (k : Fin 35) (x : F₁₁) (l : Fin 7) : L₃ :=
  24530^(x.val * columns k l)

/-- Signed seven-entry word for either of the short row residues. -/
@[expose] def shortWord (k : Fin 35) (i : Fin 2) (l : Fin 7) : L₃ :=
  if l.val < 4 then 24530^((![1,10] : Fin 2 → ℕ) i * columns k l)
  else -(24530^((![1,10] : Fin 2 → ℕ) i * columns k l))

theorem reduced_pow (a b : ℕ) :
    (24530 : L₃) ^ (a*b) = 24530^((a : F₁₁).val*b) := by
  have h : (24530 : L₃)^a = 24530^(a%11) := by
    calc
      _ = (24530 : L₃)^(a%11+11*(a/11)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul (24530 : L₃) 11,
        show (24530 : L₃)^11 = 1 by decide,one_pow,mul_one]
  rw [ZMod.val_natCast,pow_mul,pow_mul,h]

theorem bank_long (r : Fin 462) (k : Fin 35) (i : Fin 5) (l : Fin 7) :
    bank (24530 : L₃) (rowExponents r) (columns k) (i.castAdd 2) l =
      longWord k (longValues r i : F₁₁) l := by
  have hi : (i.castAdd 2).val < 5 ∨ l.val < 4 := Or.inl i.isLt
  rw [bank,ite_eq_left hi,rowExponents,Fin.addCases_left,longWord]
  exact reduced_pow _ _

theorem bank_short (r : Fin 462) (k : Fin 35) (i : Fin 2) (l : Fin 7) :
    bank (24530 : L₃) (rowExponents r) (columns k) (Fin.natAdd 5 i) l =
      shortWord k i l := by
  have hi : ¬ (Fin.natAdd 5 i).val < 5 := Nat.not_lt.mpr (Nat.le_add_right _ _)
  simp only [bank,rowExponents,Fin.addCases_right,shortWord,hi,false_or]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
