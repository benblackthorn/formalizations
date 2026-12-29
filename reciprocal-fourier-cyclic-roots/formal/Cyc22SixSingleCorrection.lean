module

public import Cyc22SixSingleProject

/-! Separate second-frequency identity for the binary lifting argument. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

/-- The unshared minority frequency is not missing. Its diagonal mass is
11 rather than zero, and 11 minus twice the minority column size is 3. -/
theorem minority_correction {q : C22ProjectiveRoot} {M D : Finset F} {y k l : F}
    {C : F → ℂ} {b : ℂ} (hl : l ≠ 0) (hoff : y + k ∉ M) (hd : D.card = 4)
    (ho : OldEquations q M D y k l C b) :
    3*b = moment q D (-k) -
      (residueError q M D y k C b 0 + residueError q M D y k C b l * capWave q (l*(-k))) := by
  have ht : ∀ r ∈ M, r - y + -k ≠ 0 := by
    intro r hr he
    have h : r = y+k := by
      calc
        r = (r-y + -k) + (y+k) := by ring
        _ = y+k := by rw [he, zero_add]
    exact hoff (h ▸ hr)
  have hu : (∑ w : F, capWave q (w*0)) = 11 := by
    have hcard : Fintype.card F = 11 := ZMod.card 11
    simp [capWave_zero, hcard]
  have hm : moment q D 0 = 4 := by
    have hf : (Finset.univ : Finset F).filter (fun x => x ∈ D) = D := by
      ext x
      simp
    simp only [moment, digit, mul_zero, capWave_zero, mul_one]
    rw [← Finset.sum_filter, hf, Finset.sum_const, hd]
    norm_num
  rw [projected_raw q hl ho ht, add_neg_cancel, hu, hm]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
