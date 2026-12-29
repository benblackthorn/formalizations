module

public import Cyc22Shared93Leading

public section

open scoped BigOperators

namespace Cyc22.Shared93.Jet

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
variable {q : ℂ}

/-- An integral coefficient vector with exactly one nonzero Taylor
coordinate among the first ten. No logarithm or analytic limit. -/
def symbol : Coeff := fun i => -((i^9).val : ℤ)

theorem symbol_at (n : ℕ) (hn : n < 10) :
    coeff symbol n = if n = 1 then 1 else 0 := by
  have read : ∀ i : Key, (symbol i : Key) = -(i^9) := by unfold symbol; decide
  calc
    _ = -(∑ i : Key, i^(n+9)) * (fact n)⁻¹ := by
      unfold coeff mass
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [read, weight, div_eq_mul_inv, pow_add]
      ring
    _ = _ := by
      rw [Digit.trace_shift n hn]
      by_cases h : n = 1
      · subst n
        simp [fact]
      · simp [h]

/-- Iterated cyclic multiplication by the delay symbol. -/
@[expose] def delay (c : Coeff) : ℕ → Coeff
  | 0 => c
  | k+1 => times symbol (delay c k)

theorem delay_ev (hq : IsPrimitiveRoot q 22) (c : Coeff) (k : ℕ) :
    ev q (delay c k) = (ev q symbol)^k * ev q c := by
  induction k with
  | zero => rw [delay, pow_zero, one_mul]
  | succ k ih =>
    rw [delay, ev_times hq, ih, pow_succ]
    ring

private theorem starts (c : Coeff) : coeff (times symbol c) 0 = 0 := by
  rw [coeff_times _ _ 0 (by decide)]
  simp [symbol_at 0 (by decide)]

private theorem follows (c : Coeff) (n : ℕ) (hn : n+1 < 10) :
    coeff (times symbol c) (n+1) = coeff c n := by
  rw [coeff_times _ _ _ hn]
  calc
    _ = ∑ i ∈ Finset.range (n+1+1), if i=1 then coeff c n else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [symbol_at i (by omega)]
      by_cases e : i=1
      · subst i
        simp
      · simp [e]
    _ = _ := by
      have h : 1 ∈ Finset.range (n+1+1) := Finset.mem_range.mpr (by omega)
      simp [h]

theorem delay_at (c : Coeff) (k n : ℕ) (hn : n < 10) :
    coeff (delay c k) n = if k ≤ n then coeff c (n-k) else 0 := by
  induction k generalizing n with
  | zero => simp [delay]
  | succ k ih =>
    cases n with
    | zero => rw [delay, starts, ite_eq_right (by omega)]
    | succ n =>
      rw [delay, follows _ _ hn, ih _ (by omega),
        show n.succ - k.succ = n-k by omega]
      by_cases h : k ≤ n
      · rw [ite_eq_left h, ite_eq_left (show k.succ ≤ n.succ by omega)]
      · rw [ite_eq_right h, ite_eq_right (show ¬k.succ ≤ n.succ by omega)]

end Cyc22.Shared93.Jet
