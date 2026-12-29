module

public import Cyc22DigitsLabelCentralDrift
import Mathlib.Data.Nat.Choose.Sum

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {C D : Keys}

theorem full_drift (p : Pencil C D 8 3) (hf : C ∪ D = Finset.univ) (hc : D.card = 5) :
    ∃ u : F, ∀ i ≤ 3, power D (i+1) = u * power D i := by
  have h₅ : (5 : F) ≠ 0 := by decide
  let u := power D 1 / 5
  have h₁ : power D 1 = 5 * u := by rw [mul_comm]; exact (div_mul_cancel₀ _ h₅).symm
  have h₂ : power D 2 = 5 * u^2 := by
    apply mul_left_cancel₀ h₅
    have ht := full_row p hf (d := 1) (i := 1) (.inl rfl) (by decide) hc
    change (5 : F) * power D 2 = power D 1 * power D 1 at ht
    rw [ht,h₁]
    ring
  refine ⟨u,extend_row _ _ 2 ?_ ?_⟩
  · intro i hi
    apply mul_left_cancel₀ h₅
    rw [full_row p hf (.inl rfl) hi hc,h₁,mul_assoc]
  · intro i hi
    apply mul_left_cancel₀ h₅
    rw [full_row p hf (.inr rfl) hi hc,h₂,mul_assoc]

theorem centered {f : F → F} {u : F} {r : ℕ}
    (h : ∀ i ≤ r, mom D f (i+1) = u * mom D f i) {j : ℕ} (hj : j ≤ r) :
    (∑ x ∈ D, f x * (x-u)^(j+1)) = 0 := by
  have hz (k : ℕ) (hk : k ∈ Finset.range (j+1)) :
      (∑ x ∈ D, f x * (x-u) * x^k) = 0 := by
    have hh := h k ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hj)
    rw [mom,mom] at hh
    have he (x : F) : f x * (x-u) * x^k =
        f x * x^(k+1) - u * (f x * x^k) := by rw [pow_succ]; ring
    simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,hh,sub_self]
  have ht (x : F) : f x * (x-u)^(j+1) =
      ∑ k ∈ Finset.range (j+1),
        f x * (x-u) * x^k * ((-u)^(j-k) * (j.choose k : F)) := by
    rw [pow_succ',← mul_assoc,sub_eq_add_neg x u,add_pow,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [ht]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [← Finset.sum_mul,hz k hk,zero_mul]

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
