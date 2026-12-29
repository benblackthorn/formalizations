module

public import Cyc22ActualPositiveTransformCRT
public import Cyc22SevenPhysical

/-!
# Read the nine signed columns in the original positive 22nd-root array

Residue labels are in ZMod 11. The CRT exponent is first taken as the
integer product of the actual representative values.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem wave_nat (q : C22ProjectiveRoot) (x : F) (n : ℕ) :
    capWave q (x * (n : F)) = (capWave q x)^n := by
  induction n with
  | zero => rw [Nat.cast_zero, mul_zero, capWave_zero, pow_zero]
  | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, capWave_add, ih, pow_succ]

/-- Read each ordered entry at its physical CRT pair. -/
theorem original_entry (q : C22ProjectiveRoot) (j a : Fin 22) :
    q.val ^ (j.val * a.val) =
      (-1 : ℂ) ^ ((c22ActualSiteParity j).val * (c22ActualSiteParity a).val) *
        capWave q (c22ActualSiteResidue j * c22ActualSiteResidue a) := by
  rw [c22ActualPositiveEntry_crt]
  have h := wave_nat q (c22ActualSiteResidue j) (c22ActualSiteResidue a).val
  rw [ZMod.natCast_zmod_val] at h
  have hw : capWave q (c22ActualSiteResidue j) =
      c22ActualCRTPrimeRoot q ^ (c22ActualSiteResidue j).val := rfl
  congr 1
  rw [h, hw, pow_mul]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
