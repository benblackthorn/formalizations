module

public import Cyc22BandEight64NoHoleEqualMeanField
public import Cyc22BandEight64FullSignedRows

public section

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

local notation "F₁₁" => ZMod 11

/-- The actual confluence is indexed by slots, not distinct column
residues. Columns with the same residue may have different last entries. -/
@[expose] def signedLeading (t : Fin 8 → F₁₁) : Matrix (Fin 8) (Fin 8) F₁₁ :=
  fun i j => Fin.addCases
    (fun r : Fin 6 => t j ^ r.val)
    (fun r : Fin 2 => slotSign j * t j ^ r.val) i

theorem constant_rows (x t : Fin 8 → F₁₁)
    (hx : Function.Injective (firstSix x)) (hy : Function.Injective (lastTwo x))
    (M : Matrix (Fin 8) (Fin 8) F₁₁[X]) (h : Scales (signedRows x t) M) :
    M.map (constantCoeff : F₁₁[X] →+* F₁₁) = signedLeading t := by
  apply Matrix.ext
  intro i j
  change (M i j).coeff 0 = signedLeading t i j
  refine Fin.addCases (m := 6) (n := 2) (fun r => ?_) (fun r => ?_) i
  · have hk : r.val < 10 := r.isLt.trans (by decide)
    rw [h.coeff,blockDeg_long,Nat.zero_add,signedRows_long _ _ hx _ _ _ hk,
      signedLeading,Fin.addCases_left]
    exact dividedWave_zero (firstSix x) r r.isLt (t j)
  · have hr : r.val < 6 := r.isLt.trans (by decide)
    have hk : r.val < 10 := hr.trans (by decide)
    rw [h.coeff,blockDeg_short,Nat.zero_add,signedRows_short _ _ hy _ _ _ hk,
      signedLeading,Fin.addCases_right]
    have eq := dividedWave_zero (lastTwo x) r hr (t j)
    rw [dividedWave,Nat.add_zero] at eq
    rw [← eq]
    ring

/-- Integral vanishing at the same primitive root passes through the
actual signed determinant, the two inverse Vandermondes and every
slot scaling before the determinant of the constant matrix is read. -/
theorem signed_leading_zero {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) (x t : Fin 8 → F₁₁)
    (hx : Function.Injective (firstSix x)) (hy : Function.Injective (lastTwo x))
    (hz : (bank ξ (fun i => (x i).val) (fun j => (t j).val)).det = 0) :
    (signedLeading t).det = 0 := by
  have ord : X^26 ∣ (signedBank x t).det := bank_order26 hξ _ _ hz expNine expNine_origin
  obtain ⟨M,hM⟩ := scaled_of_low (signedRows_low x t hx hy)
  have ten := hM.ten (inverseRows_order x _ ord)
  have hc : M.det.coeff 0 = 0 := X_pow_dvd_iff.mp ten 0 (by decide)
  rw [← constant_rows x t hx hy M hM]
  exact ((constantCoeff : F₁₁[X] →+* F₁₁).map_det M).symm.trans hc

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
