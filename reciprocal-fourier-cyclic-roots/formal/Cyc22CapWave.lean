module

public import Cyc22PrimeTwoCentres
public import Cyc22SquareNarrow
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

attribute [local instance] primeFact

/-- Wave at the given residue using the associated eleventh root. -/
@[expose] def capWave (q : C22ProjectiveRoot) (a : F) : ℂ :=
  c22ActualCRTPrimeRoot q ^ a.val

theorem capWave_zero (q : C22ProjectiveRoot) : capWave q 0 = 1 := by
  rw [capWave,ZMod.val_zero,pow_zero]

theorem capWave_ne (q : C22ProjectiveRoot) (t : F) : capWave q t ≠ 0 :=
  pow_ne_zero _ ((c22ActualCRTPrimeRoot_isPrimitiveRoot q).ne_zero (by decide))

private theorem reduce_wave (q : C22ProjectiveRoot) (m : ℕ) :
    c22ActualCRTPrimeRoot q ^ (m%11) = c22ActualCRTPrimeRoot q ^ m := by
  have h := (c22ActualCRTPrimeRoot_isPrimitiveRoot q).pow_eq_one
  calc
    _ = c22ActualCRTPrimeRoot q ^ (m%11) * (c22ActualCRTPrimeRoot q ^ 11) ^ (m/11) := by
      rw [h,one_pow,mul_one]
    _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

theorem capWave_add (q : C22ProjectiveRoot) (a b : F) :
    capWave q (a+b) = capWave q a * capWave q b := by
  rw [capWave,capWave,capWave,ZMod.val_add,reduce_wave,pow_add]

theorem ft_wave (q : C22ProjectiveRoot) (A : Signal) (r : F) :
    ft q A r = ∑ u : F, A u * capWave q (r*u) := by
  unfold ft
  unfold Legendre.Kary.Signed.C22PrimeNewton.fourierEval
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [capWave,ZMod.val_mul,reduce_wave]

/-- Translation by one annihilates every nontrivial character sum. -/
theorem capWave_sum (q : C22ProjectiveRoot) {t : F} (ht : t ≠ 0) :
    (∑ r : F, capWave q (r*t)) = 0 := by
  have hu : capWave q t ≠ 1 := by
    intro h
    apply ht
    apply ZMod.val_injective 11
    apply (c22ActualCRTPrimeRoot_isPrimitiveRoot q).pow_inj
      (ZMod.val_lt _) (ZMod.val_lt _)
    exact h.trans (capWave_zero q).symm
  let T : F ≃ F := ⟨fun x => x+1,fun x => x-1,fun x => add_sub_cancel_right _ _,
    fun x => sub_add_cancel _ _⟩
  have he := Equiv.sum_comp T (fun r : F => capWave q (r*t))
  have h : (∑ r : F, capWave q (r*t)) * (capWave q t - 1) = 0 := by
    rw [mul_sub,mul_one,sub_eq_zero,Finset.sum_mul]
    rw [← he]
    simp only [show ∀ i, T i = i+1 from fun _ => rfl,add_mul,one_mul,capWave_add]
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hu)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
