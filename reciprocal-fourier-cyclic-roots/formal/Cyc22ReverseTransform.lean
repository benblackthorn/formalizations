module

public import Cyc22ReverseAffineOrder
public import Cyc22CapWave

/-! The two unnormalized transforms retain the original q and the common slope. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Character evaluated at the scaled position. -/
noncomputable abbrev phase :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide.chi

theorem phase_zero (q : C22ProjectiveRoot) (k : F) : phase q k 0 = 1 := by
  rw [phase,SevenField.FiveSide.chi,mul_zero,capWave_zero]

theorem phase_mul (q : C22ProjectiveRoot) (k x y : F) :
    phase q k x * phase q k y = phase q k (x+y) := by
  simp only [phase,SevenField.FiveSide.chi,mul_add,capWave_add]

theorem phase_sum (q : C22ProjectiveRoot) {k : F} (hk : k ≠ 0) (u : F) :
    (∑ r : F, phase q k (r*u)) = if u = 0 then (11 : ℂ) else 0 := by
  by_cases hu : u = 0
  · subst u
    simp [phase_zero,ZMod.card]
  rw [ite_eq_right hu]
  have e (r : F) : phase q k (r*u) = capWave q (r*(k*u)) := by
    rw [phase,SevenField.FiveSide.chi, mul_left_comm k r]
  simp_rw [e]
  exact capWave_sum q (mul_ne_zero hk hu)

/-- Fourier transform read at frequencies multiplied by the chosen scale. -/
noncomputable abbrev freq (q : C22ProjectiveRoot) (k : F) (A : Signal) : Signal :=
  fun e => ft q A (k*e)

theorem freq_sum (q : C22ProjectiveRoot) (k : F) (A : Signal) (e : F) :
    freq q k A e = ∑ x : F, A x * phase q k (e*x) := by
  rw [freq,ft_wave]
  simp only [phase,SevenField.FiveSide.chi,mul_assoc]

/-- Inverse wave sum at the specified scale without division by eleven. -/
@[expose] noncomputable def backward (q : C22ProjectiveRoot) (k : F) (w : Signal) :
    Signal := fun x => ∑ e : F, w e * phase q k (-(e*x))

theorem backward_freq (q : C22ProjectiveRoot) {k : F} (hk : k ≠ 0)
    (A : Signal) (x : F) : backward q k (freq q k A) x = 11*A x := by
  unfold backward
  simp_rw [freq_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  have turn (u e : F) :
      A u * phase q k (e*u) * phase q k (-(e*x)) = A u * phase q k (e*(u-x)) := by
    rw [mul_assoc,phase_mul,mul_sub,sub_eq_add_neg]
  simp_rw [turn,← Finset.mul_sum,phase_sum q hk]
  simp [sub_eq_zero,mul_ite,mul_comm]

theorem freq_backward (q : C22ProjectiveRoot) {k : F} (hk : k ≠ 0)
    (w : Signal) (t : F) : freq q k (backward q k w) t = 11*w t := by
  rw [freq_sum]
  unfold backward
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have turn (e x : F) :
      w e * phase q k (-(e*x)) * phase q k (t*x) = w e * phase q k (x*(t-e)) := by
    rw [mul_assoc,phase_mul]
    rw [show -(e*x) + t*x = x*(t-e) by ring]
  simp_rw [turn,← Finset.mul_sum,phase_sum q hk]
  simp [sub_eq_zero,mul_ite,mul_comm]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
