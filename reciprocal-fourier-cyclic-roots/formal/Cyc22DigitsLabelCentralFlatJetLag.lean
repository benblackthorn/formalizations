module

public import Cyc22DigitsLabelCentralFlatJetContract
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Unit inverse on F11, used only off the diagonal. -/
abbrev fastRatio (z x : F) := z * x^9

theorem fast_right {x : F} (hx : x ≠ 0) (z : F) : fastRatio z x * x = z := by
  have he : x^10 = 1 := ZMod.pow_card_sub_one_eq_one hx
  rw [fastRatio,mul_assoc,← pow_succ,he,mul_one]

theorem signed_sum (N : Keys) : (∑ i, ink N i) = 11 - 2*(N.card : ℤ) := by
  have he (i : F) : ink N i = 1 - 2*(if i ∈ N then (1 : ℤ) else 0) := by
    by_cases hi : i ∈ N <;> simp [ink,hi]
  have hs : Finset.univ.filter (fun i => i ∈ N) = N := by ext i; simp
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter,hs,
    Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]; norm_num

/-- At coincidence no inverse is taken. -/
@[expose] def chip (N : Keys) (y t z : F) : ℤ :=
  if y = t then if z = t then 11 - 2*(N.card : ℤ) else 0
  else ink N (fastRatio (z-t) (y-t))

theorem chip_read (N : Keys) (y t z : F) : colourRow N y t z = chip N y t z := by
  rw [colourRow,Finset.sum_apply]
  by_cases hy : y = t
  · subst y
    by_cases hz : z = t
    · subst z
      simp [multiple,spot,chip,signed_sum]
    simp [multiple,spot,chip,hz,Ne.symm hz]
  have hu := sub_ne_zero.mpr hy
  have he : t+fastRatio (z-t) (y-t)*(y-t) = z := by rw [fast_right hu]; ring
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ (fastRatio (z-t) (y-t)))]
  · rw [multiple,spot,ite_eq_left he,mul_one,chip,ite_eq_right hy]
  intro i _ hi
  have hf : t+i*(y-t) ≠ z := by
    intro hh
    exact hi (mul_right_cancel₀ hu (add_left_cancel (hh.trans he.symm)))
  rw [multiple,spot,ite_eq_right hf,mul_zero]

/-- Mixed difference of chip values relative to the first row and column. -/
abbrev chipDiff (N : Keys) (y t : Labels) (i j : Fin 3) (z : F) :=
  chip N (y i) (t j) z - chip N (y i) (t 0) z -
    chip N (y 0) (t j) z + chip N (y 0) (t 0) z

/-- Sum of two-by-two chip differences at opposite lags. -/
abbrev lag (N : Keys) (y t : Labels) : ℤ :=
  ∑ z : F, (chipDiff N y t 1 1 z * chipDiff N y t 2 2 (-z) -
             chipDiff N y t 1 2 z * chipDiff N y t 2 1 (-z))

theorem lag_read (N : Keys) (y t : Labels) : reducedWord N y t 0 = lag N y t := by
  simp only [reducedWord,Pi.sub_apply,convolution_zero,← Finset.sum_sub_distrib,lag,
    crossDiff,Pi.add_apply,chip_read,chipDiff]

theorem lag_needed (q : C22ProjectiveRoot) {N : Keys} {y t : Labels}
    (he : signedBorder N y t 0 1 = 0) : lag N y t = 0 := by
  have hk := reduced_read q N y t
  rw [he,Pi.zero_apply,lag_read] at hk
  exact (mul_eq_zero.mp hk.symm).resolve_left (by decide)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
