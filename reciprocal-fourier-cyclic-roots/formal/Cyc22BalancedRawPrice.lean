module

public import Cyc22BalancedHorner

/-!
# Raw shift moments split into row and cyclic powers
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- First index is a row degree; second index is the cyclic degree. -/
@[expose] def atom (h : Tab) (w : F → ℤ) (j m : ℕ) : F :=
  ∑ x : F, ∑ i : F, (w x : F) * (h x i : F) * x^j * i^m

/-- Binomial coefficient times the mixed atom of complementary degrees. -/
@[expose] def raw (h : Tab) (w : F → ℤ) (n j : ℕ) : F :=
  (n.choose j : F) * atom h w j (n-j)

/-- Power sum of a weighted diagonal reading of the integer table. -/
@[expose] def price (h : Tab) (w : F → ℤ) (n : ℕ) (d : F) : F :=
  ∑ i : F, i^n * (takeAt w h d i : F)

/-- The base reindexing i ↦ i+dx changes i−dx into i; in particular
there is no factor (−1)^j on the row powers. -/
theorem price_raw (h : Tab) (w : F → ℤ) (n : ℕ) (d : F) :
    price h w n d = poly (raw h w n) n d := by
  calc
    _ = ∑ x : F, ∑ i : F, i^n * ((w x : F) * (h x (i-d*x) : F)) := by
      simp only [price, takeAt, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ x : F, ∑ i : F, (d*x+i)^n * ((w x : F) * (h x i : F)) := by
      apply Finset.sum_congr rfl
      intro x _
      have hh := slide (fun i => i^n * ((w x : F) * (h x (i-d*x) : F))) (d*x)
      rw [← hh]
      apply Finset.sum_congr rfl
      intro i _
      rw [add_sub_cancel_right, add_comm i (d*x)]
    _ = ∑ x : F, ∑ i : F, ∑ j ∈ Finset.range (n+1),
        d^j * ((n.choose j : F) * ((w x : F) * (h x i : F) * x^j * i^(n-j))) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro i _
      rw [add_pow, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow]
      ring
    _ = _ := by
      symm
      simp only [poly, raw, atom, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
