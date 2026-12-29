module

public import Cyc22DigitsLabelCentralFlatReadZero
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (sign sign_zero sign_ne sign_iff)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {u v x y z : F}

theorem mark_ratio (hv : v ≠ 0) : sign u = sign v ↔ u/v ∈ colour true := by
  rw [colour_mem,div_pow,div_eq_iff (pow_ne_zero 5 hv)]
  change _ ↔ u^5 = (1 : F)*v^5
  rw [one_mul]
  by_cases hu : u = 0
  · rw [hu,sign_zero,zero_pow (by decide : 5 ≠ 0)]
    exact iff_of_false (Ne.symm (sign_ne hv)) (Ne.symm (pow_ne_zero 5 hv))
  exact sign_iff hu hv

theorem hit_zero (x y : F) : hit x y = 0 ↔ y = x := by
  constructor
  · intro h
    by_contra hn
    exact sign_ne (sub_ne_zero.mpr hn) h
  · intro h
    rw [hit,C22Digits.Center.tone,h,sub_self,sign_zero]

/-- Sites reading equal signs at the specified endpoints. -/
@[expose] def diagonalSites (y z : F) : Keys := by
  classical
  exact Finset.univ.filter (diagonal y z)

theorem diag_mem : x ∈ diagonalSites y z ↔ diagonal y z x := by
  classical
  simp only [diagonalSites,Finset.mem_filter,Finset.mem_univ,true_and]

theorem diag_avoids (hyz : y ≠ z) (hd : diagonal y z x) : y ≠ x ∧ z ≠ x := by
  unfold diagonal at hd
  constructor
  · intro he
    exact hyz (he.trans ((hit_zero x z).mp (hd.symm.trans ((hit_zero x y).mpr he))).symm)
  · intro he
    exact hyz (((hit_zero x y).mp (hd.trans ((hit_zero x z).mpr he))).trans he.symm)

/-- The ratio is defined on all diagonal sites, and 1 is
excluded specifically because the two marked labels differ. -/
theorem diag_ratio (hyz : y ≠ z) (hx : x ∈ diagonalSites y z) :
    (y-x)/(z-x) ∈ (colour true).erase 1 := by
  have hd := diag_mem.mp hx
  have hz := sub_ne_zero.mpr (diag_avoids hyz hd).2
  refine Finset.mem_erase.mpr ⟨?_,(mark_ratio hz).mp hd⟩
  intro he
  have h := (div_eq_iff hz).mp he
  rw [one_mul] at h
  exact hyz ((sub_add_cancel y x).symm.trans ((congrArg (· + x) h).trans (sub_add_cancel z x)))

theorem ratio_solution {r : F} (hr : r ≠ 1) :
    x = (r*z-y)/(r-1) ↔ y-x = r*(z-x) := by
  rw [eq_div_iff (sub_ne_zero.mpr hr)]
  have h : x*(r-1) - (r*z-y) = (y-x) - r*(z-x) := by ring
  rw [← sub_eq_zero,h,sub_eq_zero]

theorem diagonal_size (hyz : y ≠ z) : (diagonalSites y z).card = 4 := by
  let g (r : F) := (r*z-y)/(r-1)
  have he (r : F) (hr : r ∈ (colour true).erase 1) : y-g r = r*(z-g r) :=
    (ratio_solution (Finset.mem_erase.mp hr).1).mp rfl
  have hz (r : F) (hr : r ∈ (colour true).erase 1) : z-g r ≠ 0 := by
    intro hp
    have h := he r hr
    rw [hp,mul_zero] at h
    exact hyz ((sub_eq_zero.mp h).trans (sub_eq_zero.mp hp).symm)
  have hf (r : F) (hr : r ∈ (colour true).erase 1) : (y-g r)/(z-g r) = r :=
    (div_eq_iff (hz r hr)).mpr (he r hr)
  have hu : (1 : F) ∈ colour true := colour_mem.mpr (by rw [one_pow]; rfl)
  have hk : ((colour true).erase 1).card = 4 := by
    rw [Finset.card_erase_of_mem hu,colour_size]
  refine Eq.trans (Finset.card_bij' (fun x _ => (y-x)/(z-x)) (fun r _ => g r)
    (fun _ hx => diag_ratio hyz hx) ?_ ?_ hf) hk
  · intro r hr
    apply diag_mem.mpr
    apply (mark_ratio (hz r hr)).mpr
    rw [hf r hr]
    exact (Finset.mem_erase.mp hr).2
  · intro x hx
    apply Eq.symm
    apply (ratio_solution (Finset.mem_erase.mp (diag_ratio hyz hx)).1).mpr
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr (diag_avoids hyz (diag_mem.mp hx)).2)).symm

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
