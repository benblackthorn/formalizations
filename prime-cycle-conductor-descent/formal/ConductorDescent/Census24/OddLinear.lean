module

public import ConductorDescent.Census24.OddMoments

/-!
# A common matrix over the odd multipliers

Use one modulus divisible by the nine remaining multipliers.
Rows zero to seven express the equality of the five subtotals
in each word. The other sixty rows use the lag moments at the
first twelve positive lags.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Linear

/-- Product of the primes 3, 7, 11, 13, 17, 19, 23, 29 and 37. -/
@[expose]
def base : ℕ := 23937864951

/-- Coefficients for one subtotal difference. -/
@[expose]
def mass (w : Census.Word) (d : ZMod 5) (i : ZMod 24) :=
  (if w i = d then 1 else 0) + (if w i = 0 then base-1 else 0)

/-- Coefficients for one lag moment. -/
@[expose]
def lag (w : Census.Word) (t : ZMod 24) (d : ZMod 5) (i : ZMod 24) :=
  (if w i - w (i-t) = d then 1 else 0) + (if w (i+t) - w i = d then base-1 else 0)

/-- Entry in equation j and the indicated row and site. -/
@[expose]
def entry (p : Census.Words) (j : ℕ) (r : Bool) (i : ZMod 24) : ℕ :=
  if j < 4 then
    if r then 0 else mass p.1 (↑j+1) i
  else if j < 8 then
    if r then mass p.2 (↑(j-4 : ℕ)+1) i else 0
  else
    lag (if r then p.2 else p.1) (↑((j-8)/5 : ℕ)+1) (↑(j-8 : ℕ)) i

variable {q : ℕ} {p : Census.Words} {a b : Assignment q}

private theorem negative (hq : q ∣ base) : (↑(base-1 : ℕ) : ZMod q) = -1 := by
  rw [Nat.cast_sub (by decide : 1 ≤ base), Nat.cast_one,
    (ZMod.natCast_eq_zero_iff _ _).mpr hq, zero_sub]

private theorem value (hq : q ∣ base) (x y d : ZMod 5) (v : ZMod q) :
    (↑((if x = d then 1 else 0) + (if y = 0 then base-1 else 0) : ℕ) : ZMod q) * v =
      (if x = d then v else 0) - (if y = 0 then v else 0) := by
  simp only [Nat.cast_add, Nat.cast_ite, negative hq, Nat.cast_one, Nat.cast_zero,
    add_mul, ite_mul, one_mul, zero_mul, neg_mul, sub_eq_add_neg]
  split_ifs <;> simp

private theorem mass_sum (hq : q ∣ base) {w : Census.Word} (h : Marked w a)
    (d : ZMod 5) : ∑ i, ↑(mass w d i) * a i = 0 := by
  simp only [mass, value hq, sum_sub_distrib]
  exact sub_eq_zero.mpr (h.flat d 0)

private theorem lag_sum (hq : q ∣ base) (w : Census.Word) (a : Assignment q)
    (t : ZMod 24) (d : ZMod 5) : ∑ i, ↑(lag w t d i) * a i = moment w a t d := by
  have he (i : ZMod 24) :
      (↑(lag w t d i) : ZMod q) * a i = (if w i - w (i-t) = d then a i else 0) -
        (if w (i+t) - w i = d then a i else 0) := by
    simpa only [lag, sub_eq_zero] using
      value hq (w i - w (i-t)) (w (i+t) - w i - d) d (a i)
  simp only [he, sum_sub_distrib]
  rw [← Equiv.sum_comp (Equiv.addRight t)
    (fun i => if w i - w (i-t) = d then a i else 0), ← sum_sub_distrib, moment]
  refine sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  split_ifs <;> simp

theorem equation (hq : q ∣ base) (h : Fits p a b) (j : ℕ) :
    (∑ i, ↑(entry p j false i) * a i) + (∑ i, ↑(entry p j true i) * b i) = 0 := by
  by_cases ha : j < 4
  · simp [entry, ha, mass_sum hq h.left]
  by_cases hb : j < 8
  · simp [entry, ha, hb, mass_sum hq h.right]
  simp [entry, ha, hb, lag_sum hq, h.pooled]

end Linear

end ConductorDescent.Census24.OddLabels
