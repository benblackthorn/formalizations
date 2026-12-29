module

public import Cyc22ReverseOverlapFree

/-! The minority-coefficient equation retains the full diagonal even at a free frequency. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter.Seed
  renaming fourier_add → ft_sum
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter.Seed
  renaming fourier_sub → ft_difference

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {R S C D : Keys} {A B : Signal}

theorem Chart.minority_sum (c : Chart R S C D) (g : ChannelsAt q R S C D A B) (t : F) :
    ft q B t = B 0 + ∑ x ∈ S.erase 0, (A + B) x * phase q (x * t) := by
  have sub : (∑ x ∈ S, B x * phase q (x * t)) = ∑ x : F, B x * phase q (x * t) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ n
    have b : B x = 0 := by
      by_contra h
      exact n (g.right x h)
    rw [b, zero_mul]
  rw [← Twelve.Eight.signal_link, signal, ← sub, ← Finset.add_sum_erase _ _ c.both.2,
    zero_mul, phase_zero, mul_one]
  apply congrArg (fun z : ℂ => B 0 + z)
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨n, xs⟩ := Finset.mem_erase.mp hx
  have a : A x = 0 := by
    by_contra h
    have i := Finset.mem_inter.mpr ⟨g.left x h, xs⟩
    rw [c.common, Finset.mem_singleton] at i
    exact n i
  rw [Pi.add_apply, a, zero_add]

theorem Chart.signed (c : Chart R S C D) (g : ChannelsAt q R S C D A B)
    {t : F} (ht : t ∈ D) :
    (∑ x ∈ S.erase 0, (A + B) x * phase q (x * t)) -
      (11 : ℂ) / 2 * amplitudes q (A + B) t = -B 0 := by
  have same := g.minus t ht
  rw [ft_difference] at same
  have twice : ft q (A + B) t = 2 * ft q B t := by
    rw [ft_sum, sub_eq_zero.mp same, two_mul]
  rw [amplitudes, twice, c.minority_sum g t]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
