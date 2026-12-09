module

public import CensusStatements
import Mathlib.Algebra.BigOperators.Intervals

public section

namespace Census

private def discrepancy {n : ℕ} [NeZero n] (a b : Word n) (s : ZMod n) : IntegralEisenstein :=
  if s = 0 then 0 else errorAt a b s

private theorem lag_neg {n : ℕ} [NeZero n] (w : Word n) (s : ZMod n) :
    integralLag w (-s) = star (integralLag w s) := by
  unfold integralLag
  rw [star_sum]
  rw [← Equiv.sum_comp (Equiv.addRight s)
    (fun j => integralLetter (w j) * star (integralLetter (w (j + -s))))]
  apply Finset.sum_congr rfl
  intro j _
  simp [star_mul]

private theorem discrepancy_neg {n : ℕ} [NeZero n] (a b : Word n) (s : ZMod n) :
    discrepancy a b (-s) = star (discrepancy a b s) := by
  by_cases hs : s = 0
  · simp [discrepancy,hs]
  · simp [discrepancy,hs,errorAt,lag_neg]

private theorem paritySum (f : ℕ → IntegralEisenstein) (m : ℕ) :
    ∑ i ∈ Finset.range (2*m), f i =
      (∑ i ∈ Finset.range m, f (2*i)) + ∑ i ∈ Finset.range m, f (2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    abel

private theorem sum_formula {n : ℕ} [NeZero n] (a b : Word n) (d r : ℕ) (hd : 0 < d) :
    quotientError a b d r =
      ∑ i ∈ Finset.range (n/d), discrepancy a b (↑(r+d*i)) := by
  simp [quotientError, hd.ne', discrepancy]

private theorem halves {n h : ℕ} [NeZero n] (a b : Word n) (hh : 0 < h)
    (divides : 2*h ∣ n) (r : ℕ) :
    quotientError a b h r = quotientError a b (2*h) r + quotientError a b (2*h) (r+h) := by
  obtain ⟨m, hm⟩ := divides
  have hd : 0 < 2*h := by omega
  have hd₂ : n / (2*h) = m := Nat.div_eq_of_eq_mul_right hd hm
  have hd₁ : n / h = 2*m := Nat.div_eq_of_eq_mul_right hh (hm.trans (by ring))
  rw [sum_formula a b h r hh, hd₁, paritySum, sum_formula a b _ _ hd, hd₂,
    sum_formula a b _ _ hd, hd₂]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    rw [show h*(2*i) = 2*h*i by ring]
  · apply Finset.sum_congr rfl
    intro i _
    rw [show r+h*(2*i+1) = r+h+2*h*i by ring]

private theorem reflection {n d : ℕ} [NeZero n] (a b : Word n) (hd : 0 < d) (divides : d ∣ n)
    {r : ℕ} (hr : r ≤ d) :
    quotientError a b d (d-r) = star (quotientError a b d r) := by
  obtain ⟨m,hm⟩ := divides
  have hd' : n/d = m := Nat.div_eq_of_eq_mul_right hd hm
  rw [sum_formula a b _ _ hd, sum_formula a b _ _ hd, hd', star_sum,
    ← Finset.sum_range_reflect (fun i => discrepancy a b (↑(d-r+d*i))) m]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have idx : d-r + d*(m-1-i) + (r+d*i) = n := by
    calc
      _ = (d-r+r) + d*((m-1-i)+i) := by ring
      _ = d*(1+((m-1-i)+i)) := by rw [Nat.sub_add_cancel hr]; ring
      _ = n := by rw [show 1+(m-1-i+i)=m by omega]; exact hm.symm
  have hz : (↑(d-r+d*(m-1-i)) : ZMod n) + ↑(r+d*i) = 0 := by
    rw [← Nat.cast_add, idx, ZMod.natCast_self]
  rw [eq_neg_of_add_eq_zero_left hz, discrepancy_neg]
/-- A half-period sign change and conjugate symmetry determine all lags from 0 to floor(h/2). -/
theorem halfPeriodTest (h : ℕ) (e : ℕ → IntegralEisenstein)
    (step : ∀ r < h, e (r+h) = -e r)
    (reflect : ∀ r, 0 < r → r < 2*h → e (2*h-r) = star (e r))
    (tested : ∀ r ≤ h/2, e r = 0) : ∀ r < 2*h, e r = 0 := by
  have low (r : ℕ) (hr : r < h) : e r = 0 := by
    by_cases ht : r ≤ h/2
    · exact tested r ht
    have hs : h-r < h := by omega
    have hz : e (h-r+h) = 0 := by rw [step _ hs, tested _ (by omega), neg_zero]
    have he := reflect r (by omega) (by omega)
    rw [show 2*h-r = h-r+h by omega,hz] at he
    simpa using congrArg star he.symm
  intro r hr
  by_cases small : r < h
  · exact low r small
  have hs : r-h < h := by omega
  rw [show r = r-h+h by omega, step _ hs, low _ hs, neg_zero]

/-- If the quotient at width h is exact, its double needs only lags 0 to floor(h/2). -/
theorem doubleWidthReduction : DoubleWidthReduction := by
  intro n h inst a b hh divides smaller
  constructor
  · intro all r hr
    exact all ⟨r, by omega⟩
  · intro tested r
    apply halfPeriodTest h (quotientError a b (2*h)) _ _ tested r.val r.isLt
    · intro k hk
      have he := halves a b hh divides k
      rw [smaller ⟨k,hk⟩] at he
      exact eq_neg_of_add_eq_zero_right he.symm
    · intro k _ hk
      exact reflection a b (by omega) divides hk.le

end Census
