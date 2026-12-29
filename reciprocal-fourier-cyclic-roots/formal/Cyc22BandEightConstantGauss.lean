module

import Cyc22TwelveGauss
public import Cyc22TwelveCharacter
public import Cyc22TwelveEntry

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
namespace ConstantFourier

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
  (phase phase_add phase_zero chi chi_sign chi_zero chi_minus chi_times)

/-- Fourier transform of the character at the specified frequency. -/
@[expose] def transform (q : C22ProjectiveRoot) (u : K) : ℂ :=
  ∑ t : K, chi t * phase q (t*u)

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
  renaming chi_sum → zero_sum

theorem gauss (q : C22ProjectiveRoot) (u : K) :
    transform q u = chi u * transform q 1 := by
  by_cases hu : u = 0
  · subst u
    simp only [transform, mul_zero, phase_zero, mul_one, zero_sum, chi_zero, zero_mul]
  let m : K ≃ K := ⟨fun t => t*u, fun t => t*u⁻¹,
    fun t => by simp only [mul_assoc,mul_inv_cancel₀ hu,mul_one],
    fun t => by simp only [mul_assoc,inv_mul_cancel₀ hu,mul_one]⟩
  have h : chi u * transform q u = transform q 1 := by
    unfold transform
    rw [Finset.mul_sum]
    simp only [mul_one]
    refine Eq.trans ?_ (m.sum_comp (fun t : K => chi t * phase q t))
    refine Finset.sum_congr rfl ?_
    intro t _
    change chi u * (chi t * phase q (t*u)) = chi (t*u) * phase q (t*u)
    rw [chi_times]
    ring
  have sq : chi u * chi u = 1 := by
    rcases chi_sign hu with a | a <;> simp [a]
  rw [← h, ← mul_assoc, sq, one_mul]

/-- Zero-frequency mass minus two character-weighted waves. -/
@[expose] def packet (q : C22ProjectiveRoot) (a b : K) (c e : ℂ) (t : K) : ℂ :=
  (if t = 0 then c * transform q 1 else 0) -
    chi t * (phase q (a*t) + e * phase q (b*t))

theorem inverse_value (q : C22ProjectiveRoot) (a b : K) (c e : ℂ) (x : K) :
    (∑ t : K, packet q a b c e t * phase q (-(x*t))) =
      transform q 1 * (c + chi (x-a) + e * chi (x-b)) := by
  have summand (t : K) : packet q a b c e t * phase q (-(x*t)) =
      (if t = 0 then c * transform q 1 else 0) -
      (chi t * phase q (t * -(x-a)) + e * (chi t * phase q (t * -(x-b)))) := by
    have z : (if t = 0 then c * transform q 1 else 0) * phase q (-(x*t)) =
        (if t = 0 then c * transform q 1 else 0) := by
      by_cases n : t = 0 <;> simp [n,phase_zero]
    rw [packet,sub_mul,z,show t * -(x-a) = a*t + -(x*t) by ring,
      show t * -(x-b) = b*t + -(x*t) by ring,phase_add,phase_add]
    ring
  have origin : (∑ t : K, if t = 0 then c * transform q 1 else 0) = c * transform q 1 := by
    simp
  simp only [summand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, origin]
  change c * transform q 1 - (transform q (-(x-a)) + e * transform q (-(x-b))) = _
  rw [gauss q (-(x-a)),gauss q (-(x-b)),chi_minus,chi_minus]
  ring

end ConstantFourier
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight

end
