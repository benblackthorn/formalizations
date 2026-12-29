module

public import Cyc22CenteredSine
public import Cyc22CapWave

/-! Exact eleven-point character inversion in the physical CRT convention. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
namespace Seed

/-- Unit pulse at the indicated residue of the centred example. -/
@[expose] noncomputable def spike (a : F) : Signal :=
  fun x => if x = a then 1 else 0

/-- Odd wave scaled in its argument by the given residue. -/
@[expose] noncomputable def beam (w : F → ℂ) (a : F) : Signal :=
  fun x => sine w (x * a)

private theorem scalar_sum (q : C22ProjectiveRoot) (a : F) :
    (∑ x : F, capWave q (x * a)) = 11 * spike 0 a := by
  by_cases ha : a = 0
  · subst a
    simp only [mul_zero, capWave_zero, spike, ite_true, mul_one, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]; norm_num
  · rw [capWave_sum q ha]
    simp only [spike, ite_eq_right ha, mul_zero]

/-- If the two frequencies coincided, the nontrivial fourth column would be constant. -/
theorem sine_two_ne (q : C22ProjectiveRoot) : sine (capWave q) 2 ≠ 0 := by
  intro hz
  unfold sine at hz
  have he := sub_eq_zero.mp hz
  have h4 : capWave q 4 = 1 := by
    rw [show (4 : F) = 2 + 2 by decide, capWave_add, he]
    have e := capWave_add q (-2) 2
    rw [neg_add_cancel, capWave_zero, he] at e
    exact e.symm
  have hu (n : ℕ) : capWave q ((n : F) * 4) = 1 := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, capWave_zero]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, capWave_add, ih, h4, one_mul]
  have hc (x : F) : capWave q (x * 4) = 1 := by
    simpa only [ZMod.natCast_zmod_val] using hu x.val
  have h := capWave_sum q (show (4 : F) ≠ 0 by decide)
  simp only [hc, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h
  norm_num at h

theorem fourier_spike (q : C22ProjectiveRoot) (a y : F) :
    ft q (spike a) y = capWave q (y * a) := by
  rw [ft_wave, Finset.sum_eq_single a]
  · rw [spike, ite_eq_left rfl, one_mul]
  · intro x _ hx
    rw [spike, ite_eq_right hx, zero_mul]
  · simp

private theorem beam_term (q : C22ProjectiveRoot) (a x y : F) :
    beam (capWave q) a x * capWave q (y * x) =
      capWave q (x * (y + a)) - capWave q (x * (y - a)) := by
  rw [beam, sine, sub_mul, ← capWave_add, ← capWave_add]
  rw [show x * a + y * x = x * (y + a) by ring,
    show -(x * a) + y * x = x * (y - a) by ring]

theorem fourier_beam (q : C22ProjectiveRoot) (a y : F) :
    ft q (beam (capWave q) a) y = 11 * (spike (-a) y - spike a y) := by
  rw [ft_wave]
  simp only [beam_term]
  rw [Finset.sum_sub_distrib, scalar_sum, scalar_sum, mul_sub]
  simp only [spike, sub_eq_zero, add_eq_zero_iff_eq_neg]

theorem fourier_add (q : C22ProjectiveRoot) (A B : Signal) (y : F) :
    ft q (A + B) y = ft q A y + ft q B y := by
  simp only [ft_wave, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem fourier_sub (q : C22ProjectiveRoot) (A B : Signal) (y : F) :
    ft q (A - B) y = ft q A y - ft q B y := by
  simp only [ft_wave, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem fourier_scale (q : C22ProjectiveRoot) (r : ℂ) (A : Signal) (y : F) :
    ft q (r • A) y = r * ft q A y := by
  simp only [ft_wave, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

end Seed
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
