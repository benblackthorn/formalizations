module

public import Cyc22TwelveCharacter
public import Cyc22TwelveInversion
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.EquivFin

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

/-- Negative-frequency character sum at one. -/
@[expose] def tau (q : C22ProjectiveRoot) := dual q chi 1

theorem chi_sum : (∑ y : K, chi y) = 0 := by
  let e : K ≃ K := ⟨fun x => -x, fun x => -x, neg_neg, neg_neg⟩
  have h : (∑ y : K, chi (-y)) = ∑ y : K, chi y := e.sum_comp chi
  simp only [chi_minus, Finset.sum_neg_distrib] at h
  have hz : (2:ℂ) * ∑ y : K, chi y = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact h.symm
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem chi_dual (q : C22ProjectiveRoot) (x : K) :
    dual q chi x = tau q * chi x := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  by_cases hx : x = 0
  · simp [hx,dual,phase_zero,chi_zero,chi_sum]
  let e : K ≃ K := Equiv.ofBijective (fun v => x*v)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => mul_left_cancel₀ hx h,rfl⟩)
  have hs : chi x * chi x = 1 := by
    rcases chi_sign hx with h | h <;> simp [h]
  have h : (∑ v : K, chi (x*v) * phase q (-(x*v))) = tau q := by
    unfold tau dual
    apply Fintype.sum_equiv e
    intro v
    rw [one_mul]; rfl
  rw [← h, Finset.sum_mul]
  unfold dual
  apply Finset.sum_congr rfl
  intro v _
  rw [chi_times]
  calc
    _ = (chi x * chi x) * (chi v * phase q (-(x*v))) := by rw [hs,one_mul]
    _ = _ := by ring

theorem tau_ne (q : C22ProjectiveRoot) : tau q ≠ 0 := by
  intro h
  have he := inverse_right q chi 1
  simp only [signal, chi_dual, h, zero_mul, Finset.sum_const_zero, chi_one, mul_one] at he
  exact (by norm_num : (0:ℂ) ≠ 11) he

theorem shifted_dual (q : C22ProjectiveRoot) (z x : K) :
    dual q (fun y => chi (y-z)) x = phase q (-(x*z)) * (tau q * chi x) := by
  rw [← chi_dual]
  unfold dual
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight (-z))
  intro y
  change chi (y-z) * phase q (-(x*y)) =
    phase q (-(x*z)) * (chi (y + -z) * phase q (-(x*(y + -z))))
  rw [sub_eq_add_neg, mul_left_comm (phase q (-(x*z))), ← phase_add,
    show -(x*z) + -(x*(y + -z)) = -(x*y) by ring]

theorem shifted_difference (q : C22ProjectiveRoot) (z x : K) :
    dual q (fun y => chi (y-z)) x - dual q (fun y => chi (y-z)) (x-1) =
      tau q * (phase q (-(x*z)) * (chi x - phase q z * chi (x-1))) := by
  rw [shifted_dual, shifted_dual, show -((x-1)*z) = -(x*z) + z by ring, phase_add]
  ring

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
