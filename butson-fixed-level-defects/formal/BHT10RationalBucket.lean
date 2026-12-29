module

public import BHC5CyclotomicSlots
public import BHC5FourierLetter
import Mathlib.Algebra.Polynomial.Coeff

public section

/-! One rational relation at the actual primitive fifth root.
Remove the common fourth bucket and test a polynomial of degree < 4.
Cyclo.rat_zero is the minimum-polynomial step, not a dimension assumption. -/
noncomputable section
open Butson.FourierLetter Butson.SheetMeasure
namespace BHT10.OrderTen.FiveCycle
local notation "Key" => (ZMod 5)
/-- Sum rational values of a five-element function over one exponent class. -/
@[expose] def bucket (e : Key → Key) (v : Key → ℚ) (k : Key) : ℚ :=
  ∑ b : Key, if e b = k then v b else 0

theorem collect_bucket (ξ : ℂ) (e : Key → Key) (v : Key → ℚ) :
    (∑ k : Key, tone ξ k * (algebraMap ℚ ℂ) (bucket e v k)) =
      ∑ b : Key, tone ξ (e b) * (algebraMap ℚ ℂ) (v b) := by
  simp only [bucket, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [Finset.sum_eq_single_of_mem (e b) (Finset.mem_univ _)]
  · rw [ite_eq_left rfl]
  · intro k _ hk
    rw [ite_eq_right (Ne.symm hk), map_zero, mul_zero]

private theorem expand_five (f : Key → ℂ) :
    (∑ i : Key, f i) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  have five_distinct : (Finset.univ : Finset Key) = {0,1,2,3,4} ∧
      (0 : Key) ∉ ({1,2,3,4} : Finset Key) ∧ (1 : Key) ∉ ({2,3,4} : Finset Key) ∧
      (2 : Key) ∉ ({3,4} : Finset Key) ∧ (3 : Key) ∉ ({4} : Finset Key) := by decide
  obtain ⟨u,h₀,h₁,h₂,h₃⟩ := five_distinct
  rw [u, Finset.sum_insert h₀, Finset.sum_insert h₁, Finset.sum_insert h₂,
    Finset.sum_insert h₃, Finset.sum_singleton]

open Polynomial

/-- Degree-at-most-three polynomial from eliminating the fourth power by the fifth-root relation. -/
private def low (c : Key → ℚ) : ℚ[X] :=
  C (c 0-c 4) + (C (c 1-c 4) + (C (c 2-c 4) + C (c 3-c 4)*X)*X)*X

private theorem high_zero (c : Key → ℚ) (m : ℕ) : (low c).coeff (m+4) = 0 := by
  have shift (a : ℚ) (p : ℚ[X]) (n : ℕ) :
      (C a + p * X).coeff (n+1) = p.coeff n := by simp
  unfold low
  rw [shift _ _ (m+3), shift _ _ (m+2), shift _ _ (m+1)]
  simp

theorem equal_buckets {ξ : ℂ} (hz : IsPrimitiveRoot ξ 5) (c : Key → ℚ)
    (h : (∑ k : Key, tone ξ k * (algebraMap ℚ ℂ) (c k)) = 0) :
    ∀ i j : Key, c i = c j := by
  have hχ : (∑ k : Key, tone ξ k) = 0 := by
    simpa only [one_mul, ite_eq_right (show (1 : Key) ≠ 0 by decide)] using tone_sum hz (1 : Key)
  have e : (∑ k : Key, tone ξ k * (algebraMap ℚ ℂ) (c k-c 4)) = 0 := by
    simp only [_root_.map_sub, mul_sub, Finset.sum_sub_distrib, h,
      ← Finset.sum_mul, hχ, zero_mul, sub_zero]
  have hp : low c = 0 := by
    apply Cyclo.rat_zero hz
    · apply (degree_lt_iff_coeff_zero _ _).mpr
      intro n hn
      have above : Nat.totient 5 ≤ n := by simpa using hn
      rw [show Nat.totient 5 = 4 by decide] at above
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le above
      rw [Nat.add_comm 4 m, high_zero]
    · refine Eq.trans ?_ e
      rw [expand_five]
      have vals : (0 : Key).val = 0 ∧ (1 : Key).val = 1 ∧ (2 : Key).val = 2 ∧
          (3 : Key).val = 3 := by decide
      obtain ⟨v₀,v₁,v₂,v₃⟩ := vals
      simp only [low, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, eval_add,
        eval_mul, eval_C, eval_X, tone, v₀, v₁, v₂, v₃, sub_self, _root_.map_zero, mul_zero]
      ring
  have eq (k : Key) : c k = c 4 := by
    have read (n : ℕ) : (low c).coeff n = 0 := by rw [hp, coeff_zero]
    have shift (a : ℚ) (p : ℚ[X]) (n : ℕ) :
        (C a + p * X).coeff (n+1) = p.coeff n := by simp
    apply sub_eq_zero.mp
    rcases (show ∀ x : Key, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 by decide) k with
      rfl | rfl | rfl | rfl | rfl
    · simpa [low] using read 0
    · have e₁ := read 1
      rw [low, shift _ _ 0] at e₁
      simpa using e₁
    · have e₂ := read 2
      rw [low, shift _ _ 1, shift _ _ 0] at e₂
      simpa using e₂
    · have e₃ := read 3
      rw [low, shift _ _ 2, shift _ _ 1, shift _ _ 0] at e₃
      simpa using e₃
    · exact sub_self _
  exact fun i j => (eq i).trans (eq j).symm

end BHT10.OrderTen.FiveCycle
end
