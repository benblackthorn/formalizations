module

public import Cyc22Shared93Moments

public section

open scoped BigOperators

namespace Cyc22.Shared93.Jet

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
variable {q : ℂ}

/-- Difference of the jet masses at one and zero. -/
def delta : Coeff := pulse 1 - pulse 0

private theorem delta_zero : coeff delta 0 = 0 := by
  rw [delta, coeff_sub]
  unfold coeff
  rw [mass_pulse, mass_pulse]
  simp [weight]

private theorem delta_one : coeff delta 1 = 1 := by
  rw [delta, coeff_sub]
  unfold coeff
  rw [mass_pulse, mass_pulse]
  simp [weight, fact]

private def raised (c : Coeff) : ℕ → Coeff
  | 0 => c
  | k+1 => times (raised c k) delta

private theorem raised_ev (hq : IsPrimitiveRoot q 22) (c : Coeff) (n : ℕ) :
    ev q (raised c n) = (slope q)^n * ev q c := by
  have hd : ev q delta = slope q := by
    unfold ev delta slope
    rw [mass_sub, mass_pulse, mass_pulse, W_zero]
  induction n with
  | zero => rw [raised, pow_zero, one_mul]
  | succ n ih =>
    rw [raised, ev_times hq, ih, hd, pow_succ]
    ring

private theorem crest (c : Coeff) (n : ℕ) (hn : n < 10) :
    (∀ i, i < n → coeff (raised c n) i = 0) ∧ coeff (raised c n) n = aug c := by
  induction n with
  | zero =>
    exact ⟨fun i hi => (Nat.not_lt_zero i hi).elim, coeff_zero c⟩
  | succ n ih =>
    obtain ⟨lower, top⟩ := ih (by omega)
    constructor
    · intro j hj
      rw [raised, coeff_times _ _ j (by omega)]
      apply Finset.sum_eq_zero
      intro i hi
      have h := Finset.mem_range.mp hi
      by_cases small : i < n
      · rw [lower i small, zero_mul]
      · rw [show j-i = 0 by omega, delta_zero, mul_zero]
    · have gone : (∑ i ∈ Finset.range n, coeff (raised c n) i *
          coeff delta (n+1-i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [lower i (Finset.mem_range.mp hi), zero_mul]
      rw [raised, coeff_times _ _ _ hn, Finset.sum_range_succ,
        Finset.sum_range_succ, gone, top, show n+1-n = 1 by omega,
        Nat.sub_self, delta_zero, delta_one, mul_zero, mul_one, zero_add, add_zero]

/-- Vanishing of the earlier moments gives an actual integral
quotient by the specified power of ψ−1. -/
theorem peel_exact (hq : IsPrimitiveRoot q 22) (c : Coeff) (n : ℕ) (hn : n < 10)
    (low : ∀ i, i < n → coeff c i = 0) :
    ∃ d : Coeff, ev q c = (slope q)^n * ev q d ∧ coeff c n = aug d := by
  induction n with
  | zero => exact ⟨c, by rw [pow_zero, one_mul], coeff_zero c⟩
  | succ n ih =>
    obtain ⟨e, he, high⟩ := ih (by omega) (fun i hi => low i (by omega))
    have z : aug e = 0 := high.symm.trans (low n (by omega))
    obtain ⟨d, hd⟩ := divide hq e z
    have h : ev q c = (slope q)^(n+1) * ev q d := by
      rw [he, hd, pow_succ, mul_assoc]
    have equal := same hq (h.trans (raised_ev hq d (n+1)).symm) hn
    exact ⟨d, h, equal.trans (crest d _ hn).2⟩

theorem after_dividing (hq : IsPrimitiveRoot q 22) (c : Coeff) (n : ℕ)
    (hn : n < 10) (low : ∀ i, i < n → coeff c i = 0) :
    specializes q (ev q c / (slope q)^n) (coeff c n) := by
  obtain ⟨d,e,r⟩ := peel_exact hq c n hn low
  refine ⟨d, ?_, r.symm⟩
  rw [e, div_eq_mul_inv, mul_comm ((slope q)^n), mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n (slope_ne hq)), mul_one]

end Cyc22.Shared93.Jet
