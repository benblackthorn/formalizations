module

public import Cyc22BandEight64NoHoleInverseBlocks
public import Cyc22BandEight64FullSignedOrder
public import Cyc22BandEight64NoHoleConstantRows

public section

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

local notation "F₁₁" => ZMod 11

/-- Full signed evaluation matrix from the exponential table. -/
@[expose] def signedBank (x t : Fin 8 → F₁₁) : Matrix (Fin 8) (Fin 8) F₁₁[X] :=
  bank expNine (fun i => (x i).val) (fun j => (t j).val)

/-- Full signed evaluation rows after block inversion. -/
@[expose] def signedRows (x t : Fin 8 → F₁₁) : Matrix (Fin 8) (Fin 8) F₁₁[X] :=
  inverseRows x (signedBank x t)

/-- The even sign is +1, the odd sign is −1, independently of the residue. -/
@[expose] def slotSign (j : Fin 8) : F₁₁ := if j.val < 4 then 1 else -1

export Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  (power_read)

theorem signedRows_long (x t : Fin 8 → F₁₁) (inj : Function.Injective (firstSix x))
    (r : Fin 6) (j : Fin 8) (k : ℕ) (hk : k < 10) :
    (signedRows x t (r.castAdd 2) j).coeff k =
      remainder (firstSix x) k r * waveCoeff (t j) k := by
  rw [signedRows,inverseRows_long]
  apply liftColumn_coeff _ inj
  intro i
  have hi : (i.castAdd 2).val < 6 ∨ j.val < 4 := Or.inl i.isLt
  simp only [signedBank,bank,ite_eq_left hi]
  exact power_read _ _ k hk

theorem signedRows_short (x t : Fin 8 → F₁₁) (inj : Function.Injective (lastTwo x))
    (r : Fin 2) (j : Fin 8) (k : ℕ) (hk : k < 10) :
    (signedRows x t (Fin.natAdd 6 r) j).coeff k =
      remainder (lastTwo x) k r * (slotSign j * waveCoeff (t j) k) := by
  rw [signedRows,inverseRows_short]
  apply liftColumn_coeff _ inj
  intro i
  by_cases hj : j.val < 4
  · have hi : (Fin.natAdd 6 i).val < 6 ∨ j.val < 4 := Or.inr hj
    simp only [signedBank,bank,ite_eq_left hi,slotSign,ite_eq_left hj,one_mul]
    exact power_read _ _ k hk
  · have hn : ¬ (Fin.natAdd 6 i).val < 6 := Nat.not_lt.mpr (Nat.le_add_right 6 i.val)
    simp only [signedBank,bank,ite_eq_right (not_or.mpr ⟨hn,hj⟩),slotSign,ite_eq_right hj,
      coeff_neg,neg_one_mul,mul_neg]
    exact congrArg Neg.neg (power_read _ _ k hk)

theorem signedRows_low (x t : Fin 8 → F₁₁)
    (hx : Function.Injective (firstSix x)) (hy : Function.Injective (lastTwo x)) :
    ∀ i j k, k < blockDeg i → (signedRows x t i j).coeff k = 0 := by
  intro i
  refine Fin.addCases (m := 6) (n := 2) (fun r => ?_) (fun r => ?_) i
  · intro j k hk
    rw [blockDeg_long] at hk
    have h : k < 10 := hk.trans (r.isLt.trans (by decide))
    rw [signedRows_long _ _ hx _ _ _ h,remainder_below _ _ _ hk,zero_mul]
  · intro j k hk
    rw [blockDeg_short] at hk
    have h : k < 10 := hk.trans (r.isLt.trans (by decide))
    rw [signedRows_short _ _ hy _ _ _ h,remainder_below _ _ _ hk,zero_mul]

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
