module

import Cyc22Shared93Phase
public import Cyc22BandEightOneRepeatAffineMatrix
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits renaming root11 → primitive
open Legendre.Kary.Signed.C22PrimeNewton renaming F → K
open Cyc22.Shared93 renaming cut_pow → reduce_power

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

private def oddLift11 (u : K) : ℕ :=
  if u.val % 2 = 1 then u.val else u.val+11

/-- A bounded check on the eleven actual residues, not on determinant masks. -/
private theorem oddLift11_spec : ∀ u : K, u ≠ 0 →
    oddLift11 u % 2 = 1 ∧ oddLift11 u % 11 = u.val ∧ (oddLift11 u).Coprime 22 := by
  decide

/-- The actual mounted root is a primitive power of the supplied root, with
the same parity sign and its order-eleven character scaled by y*d. -/
theorem exists_affine_phase_power
    (q : C22ProjectiveRoot) {y d : K} (hy : y ≠ 0) (hd : d ≠ 0) :
    ∃ e : ℕ, e % 2 = 1 ∧ e % 11 = (y*d).val ∧ e.Coprime 22 ∧
      ∃ q' : C22ProjectiveRoot, q'.val = q.val^e ∧
        q'.val^12 = (q.val^12)^((y*d).val) ∧ AffinePhase q q' y d := by
  let e := oddLift11 (y*d)
  have he : e % 2 = 1 ∧ e % 11 = (y*d).val ∧ e.Coprime 22 :=
    oddLift11_spec (y*d) (mul_ne_zero hy hd)
  let q' : C22ProjectiveRoot := ⟨q.val^e,q.property.pow_of_coprime e he.2.2⟩
  have hpow : q'.val^12 = (q.val^12)^((y*d).val) := by
    change (q.val^e)^12 = (q.val^12)^((y*d).val)
    calc
      _ = (q.val^12)^e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm e 12]
      _ = (q.val^12)^(e % 11) := by
        rw [reduce_power (primitive q).pow_eq_one]
      _ = _ := by rw [he.2.1]
  exact ⟨e,he.1,he.2.1,he.2.2,q',rfl,hpow,affinePhase_of_twelfth_power q q' y d hpow⟩

theorem exists_affine_phase_root
    (q : C22ProjectiveRoot) {y d : K} (hy : y ≠ 0) (hd : d ≠ 0) :
    ∃ q' : C22ProjectiveRoot, AffinePhase q q' y d := by
  obtain ⟨_,_,_,_,q',_,_,hq'⟩ := exists_affine_phase_power q hy hd
  exact ⟨q',hq'⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
