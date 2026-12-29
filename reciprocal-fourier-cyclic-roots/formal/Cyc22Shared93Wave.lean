module

public import Cyc22Shared93Vandermonde

public section

open scoped BigOperators

namespace Cyc22.Shared93.Dual

open Jet
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Natural residue representative regarded as an integer. -/
def integer (x : Key) : ℤ := x.val

theorem recover_integer (x : Key) : (integer x : Key) = x := by
  revert x
  unfold integer
  decide

/-- Integer lift of the normalized row selector on a given key set. -/
noncomputable def wave (E : Finset Key) (i : ℕ) (t : Key) : Coeff :=
  fun a => ∑ x ∈ E, scale (integer (dual E i x)) (pulse (x*t)) a

/-- Dual wave shifted to the common order by convolution delay. -/
@[expose] noncomputable def aligned (E : Finset Key) (r i : ℕ) (t : Key) : Coeff :=
  delay (wave E i t) (r-i)

theorem wave_ev (q : ℂ) (E : Finset Key) (i : ℕ) (t : Key) :
    ev q (wave E i t) =
    ∑ x ∈ E, (integer (dual E i x) : ℂ) * W q (x*t) := by
  unfold wave ev
  rw [mass_sum]
  simp only [mass_scale, mass_pulse]

theorem wave_at (E : Finset Key) (i n : ℕ) (t : Key) :
    coeff (wave E i t) n = moment E (dual E i) n / fact n * t^n := by
  unfold wave coeff
  rw [mass_sum]
  simp only [moment, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [mass_scale, mass_pulse, recover_integer, weight, mul_pow, div_eq_mul_inv]
  ring

theorem aligned_ev {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (E : Finset Key) (r i : ℕ) (t : Key) :
    ev q (aligned E r i t) = (ev q symbol)^(r-i) *
      ∑ x ∈ E, (integer (dual E i x) : ℂ) * W q (x*t) := by
  rw [aligned, delay_ev hq, wave_ev]

theorem aligned_at (E : Finset Key) (r i k : ℕ) (hi : i ≤ r) (t : Key)
    (hk : r+k < 10) : coeff (aligned E r i t) (r+k) =
      moment E (dual E i) (i+k) / fact (i+k) * t^(i+k) := by
  rw [aligned, delay_at _ _ _ hk, ite_eq_left (by omega), show r+k-(r-i) = i+k by omega, wave_at]

theorem begin_at (E : Finset Key) (r i : ℕ) (hi : i ≤ r)
    (hr : r < E.card) (ht : r < 10) (t : Key) :
    (∀ n, n < r → coeff (aligned E r i t) n = 0) ∧
    coeff (aligned E r i t) r = t^i := by
  constructor
  · intro n hn
    rw [aligned, delay_at _ _ _ (by omega : n < 10)]
    split
    · have h : n-(r-i) < i := by omega
      rw [wave_at, dual_at E i (n-(r-i)) (by omega), ite_eq_right (by omega), zero_div, zero_mul]
    · rfl
  · have head := aligned_at E r i 0 hi t (by omega)
    simp only [Nat.add_zero] at head
    rw [head, dual_at E i i (by omega), ite_eq_left rfl, div_self (fact_ne i (by omega)), one_mul]

end Cyc22.Shared93.Dual
