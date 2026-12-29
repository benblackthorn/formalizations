module

public import Cyc22BalancedFromMask

/-!
# Distinct-root coefficient recovery for the short and long equations
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Descending order, with n counting the coefficients, not the degree. -/
@[expose] def nest (a : ℕ → F) : ℕ → F → F
  | 0, _ => 0
  | n+1, t => a n + t*nest a n t

private theorem lower (a : ℕ → F) (n : ℕ) (x y : F) :
    nest a (n+1) x - nest a (n+1) y =
      (x-y)*nest (fun j => nest a (j+1) y) n x := by
  induction n with
  | zero => simp [nest]
  | succ n ih =>
    let b := fun j => nest a (j+1) y
    change (a (n+1) + x*nest a (n+1) x) - (a (n+1) + y*nest a (n+1) y) =
      (x-y)*(nest a (n+1) y + x*nest b n x)
    rw [sub_eq_iff_eq_add.mp ih]
    ring

theorem nest_zero (n : ℕ) {T : Finset F} (ht : n ≤ T.card) (a : ℕ → F)
    (h : ∀ x ∈ T, nest a n x = 0) : ∀ i < n, a i = 0 := by
  induction n generalizing T a with
  | zero => intro i hi; omega
  | succ n ih =>
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    let b := fun j => nest a (j+1) y
    have hb (x : F) (hx : x ∈ T.erase y) : nest b n x = 0 := by
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hx
      have he := lower a n x y
      rw [h x hm, h y hy, sub_self] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr hne)
    have card : n ≤ (T.erase y).card := by rw [Finset.card_erase_of_mem hy]; omega
    have hh := ih card b hb
    have hc (i : ℕ) (hi : i < n+1) : nest a (i+1) y = 0 := by
      rcases eq_or_lt_of_le (show i ≤ n by omega) with rfl | hl
      · exact h _ hy
      · exact hh i hl
    intro i hi
    have he := hc i hi
    rw [nest] at he
    have hp : nest a i y = 0 := by
      cases i with
      | zero => rfl
      | succ i => exact hc i (by omega)
    rwa [hp,mul_zero,add_zero] at he

/-- Ascending order, with n the maximum possible degree. -/
@[expose] def poly (a : ℕ → F) (n : ℕ) (t : F) : F :=
  ∑ i ∈ Finset.range (n+1), t^i * a i

theorem nest_sum (a : ℕ → F) (n : ℕ) (t : F) :
    nest a (n+1) t = ∑ i ∈ Finset.range (n+1), t^i * a (n-i) := by
  induction n with
  | zero => simp [nest]
  | succ n ih =>
    rw [nest, Finset.sum_range_succ', ih, Finset.mul_sum]
    simp only [Nat.add_sub_add_right, Nat.sub_zero, pow_zero, one_mul, pow_succ', mul_assoc]
    rw [add_comm]

theorem recover (n : ℕ) {T : Finset F} (ht : n < T.card) (a : ℕ → F)
    (h : ∀ x ∈ T, poly a n x = 0) : ∀ i ≤ n, a i = 0 := by
  let b := fun j => a (n-j)
  have hb (x : F) (hx : x ∈ T) : nest b (n+1) x = 0 := by
    rw [nest_sum, ← h x hx]
    apply Finset.sum_congr rfl
    intro i hi
    have eq : n-(n-i) = i := by have := Finset.mem_range.mp hi; omega
    unfold b
    rw [eq]
  intro i hi
  have he := nest_zero (n+1) ht b hb (n-i) (by omega)
  simpa only [b,show n-(n-i) = i by omega] using he

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
