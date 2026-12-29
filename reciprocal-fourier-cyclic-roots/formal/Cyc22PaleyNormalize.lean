module

public import Cyc22DigitsLabelCentralNormalize
public import Cyc22PaleyTwoKeys
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits.Center
  renaming localKey → twoCoord
/-- Affine map taking zero and one to the two prescribed residues. -/
@[expose] def twoLift (h k i : F) : F := (k-h)*i+h

/-- Image of the residue set in normalized two-point coordinates. -/
@[expose] def normalKeys (h k : F) (E : Keys) : Keys := E.image (twoCoord h k)

theorem lift_first (h k : F) : twoLift h k 0 = h := by
  rw [twoLift,mul_zero,zero_add]

theorem lift_second (h k : F) : twoLift h k 1 = k := by
  rw [twoLift,mul_one,sub_add_cancel]

theorem lift_coord {h k : F} (hn : h ≠ k) (r : F) :
    twoLift h k (twoCoord h k r) = r := by
  rw [twoLift,twoCoord,mul_comm (k-h),div_mul_cancel₀ _ (sub_ne_zero.mpr hn.symm),
    sub_add_cancel]

theorem coord_lift {h k : F} (hn : h ≠ k) (i : F) :
    twoCoord h k (twoLift h k i) = i := by
  rw [twoCoord,twoLift,add_sub_cancel_right,mul_comm (k-h)]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hn.symm)
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hn.symm)]

theorem twoCoord_inj {h k : F} (hn : h ≠ k) : Function.Injective (twoCoord h k) :=
  Function.LeftInverse.injective (f := twoCoord h k) (g := twoLift h k) (lift_coord hn)

theorem twoLift_inj {h k : F} (hn : h ≠ k) : Function.Injective (twoLift h k) :=
  Function.LeftInverse.injective (f := twoLift h k) (g := twoCoord h k) (coord_lift hn)

theorem lift_normal {h k : F} (hn : h ≠ k) (E : Keys) :
    (normalKeys h k E).image (twoLift h k) = E := by
  simp [normalKeys,Finset.image_image,Function.comp_def,lift_coord hn]

theorem mem_normalKeys {h k r : F} {E : Keys} (hn : h ≠ k) :
    r ∈ normalKeys h k E ↔ twoLift h k r ∈ E := by
  constructor
  · intro hr
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
    rwa [lift_coord hn]
  · intro hr
    exact Finset.mem_image.mpr ⟨_,hr,coord_lift hn _⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
