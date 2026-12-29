module

public import Cyc22BandEight54Division
public import Cyc22BandEight54Inverse
public import Cyc22BandEight64FullSignedRows

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open Polynomial
open scoped BigOperators
open NoHole64

noncomputable section

local notation "F₁₁" => ZMod 11

/-- Signed evaluation matrix from the exponential table and the given indices. -/
@[expose] def signedBank (x t : Fin 8 → F₁₁) : Matrix (Fin 8) (Fin 8) F₁₁[X] :=
  bank expNine (fun i => (x i).val) (fun j => (t j).val)

/-- Block-transformed rows of the signed evaluation matrix. -/
@[expose] def signedRows (x t : Fin 8 → F₁₁) : Matrix (Fin 8) (Fin 8) F₁₁[X] :=
  inverseBlocks x (signedBank x t)

export Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  (power_read)

theorem signedRows_long (x t : Fin 8 → F₁₁) (inj : Function.Injective (firstFive x))
    (r : Fin 5) (j : Fin 8) (k : ℕ) (hk : k < 10) :
    (signedRows x t (r.castAdd 3) j).coeff k =
      remainder (firstFive x) k r * waveCoeff (t j) k := by
  rw [signedRows,inverseBlocks_long]
  apply liftColumn_coeff _ inj
  intro i
  have hi : (i.castAdd 3).val < 5 ∨ j.val < 4 := Or.inl i.isLt
  simp only [signedBank,bank,ite_eq_left hi]
  exact power_read _ _ k hk

theorem signedRows_short (x t : Fin 8 → F₁₁) (inj : Function.Injective (lastThree x))
    (r : Fin 3) (j : Fin 8) (k : ℕ) (hk : k < 10) :
    (signedRows x t (Fin.natAdd 5 r) j).coeff k =
      remainder (lastThree x) k r * (FullSigned.slotSign j * waveCoeff (t j) k) := by
  rw [signedRows,inverseBlocks_short]
  apply liftColumn_coeff _ inj
  intro i
  by_cases hj : j.val < 4
  · have hi : (Fin.natAdd 5 i).val < 5 ∨ j.val < 4 := Or.inr hj
    simp only [signedBank,bank,ite_eq_left hi,FullSigned.slotSign,ite_eq_left hj,one_mul]
    exact power_read _ _ k hk
  · have hn : ¬ (Fin.natAdd 5 i).val < 5 := Nat.not_lt.mpr (Nat.le_add_right 5 i.val)
    simp only [signedBank,bank,ite_eq_right (not_or.mpr ⟨hn,hj⟩),
      FullSigned.slotSign,ite_eq_right hj,
      coeff_neg,neg_one_mul,mul_neg]
    exact congrArg Neg.neg (power_read _ _ k hk)

theorem signedRows_low (x t : Fin 8 → F₁₁)
    (hx : Function.Injective (firstFive x)) (hy : Function.Injective (lastThree x)) :
    ∀ i j k, k < rowOrder i → (signedRows x t i j).coeff k = 0 := by
  intro i
  refine Fin.addCases (m := 5) (n := 3) (fun r => ?_) (fun r => ?_) i
  · intro j k hk
    rw [rowOrder_long] at hk
    have h : k < 10 := hk.trans (r.isLt.trans (by decide))
    rw [signedRows_long _ _ hx _ _ _ h,remainder_below _ _ _ hk,zero_mul]
  · intro j k hk
    rw [rowOrder_short] at hk
    have h : k < 10 := hk.trans (r.isLt.trans (by decide))
    rw [signedRows_short _ _ hy _ _ _ h,remainder_below _ _ _ hk,zero_mul]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
