module

public import Cyc22PaleyBandSevenSingleInterpolate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

variable {q : C22ProjectiveRoot} {K H N : Keys} {A : Signal}

/-- Linear combination of weighted wave sums over two sets. -/
@[expose] def functional (q : C22ProjectiveRoot) (w : Signal)
    (b : ℂ) (H N : Keys) (k : F) : ℂ :=
  (∑ t ∈ H, w t * capWave q (t*k)) + b * (∑ t ∈ N, capWave q (t*k))

theorem paired_sum (ha : Within K A) (hz : Zeros H (ft q A))
    (w : Signal) (b : ℂ) (N : Keys) :
    ∑ k ∈ K, A k * functional q w b H N k = b * (∑ t ∈ N, ft q A t) := by
  have h₀ : (∑ k ∈ K, A k * (∑ t ∈ H, w t * capWave q (t*k))) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t ht => ?_
    have he := hz t ht
    rw [within_ft q ha] at he
    calc
      _ = w t * (∑ k ∈ K, A k * capWave q (t*k)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [he,mul_zero]
  simp only [functional,mul_add,Finset.sum_add_distrib,h₀,zero_add]
  simp only [Finset.mul_sum,within_ft q ha]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact Finset.sum_congr rfl fun k _ => by ring

/-- An exact dual test, using a single live coefficient of A for
the return direction. No matrix-rank or norm-bound premise remains. -/
theorem circuit_iff (hk : K.card = H.card+1)
    (ha : Within K A) (hz : Zeros H (ft q A)) (hne : A ≠ 0) :
    Circuit q K H N ↔ (∑ t ∈ N, ft q A t) = 0 := by
  constructor
  · rintro ⟨w,b,hb,he⟩
    have hu : b * (∑ t ∈ N, ft q A t) = 0 := by
      rw [← paired_sum ha hz w b N]
      refine Finset.sum_eq_zero fun k h => ?_
      rw [functional,he k h,mul_zero]
    exact (mul_eq_zero.mp hu).resolve_left hb
  · intro he
    obtain ⟨j,hj⟩ : ∃ j, A j ≠ 0 := by
      by_contra hh
      exact hne (funext fun j => not_ne_iff.mp fun hn => hh ⟨j,hn⟩)
    have hm := ha j hj
    have ht : H.card = (K.erase j).card := by rw [Finset.card_erase_of_mem hm,hk]; omega
    obtain ⟨w,hw,hg⟩ := interpolate q ht (fun k => -(∑ t ∈ N, capWave q (t*k)))
    have hzero (k : F) (h : k ∈ K.erase j) : functional q w 1 H N k = 0 := by
      have hu := hg k h
      rw [within_ft q hw] at hu
      rw [functional,one_mul]
      simpa only [mul_comm k] using add_eq_zero_iff_eq_neg.mpr hu
    refine ⟨w,1,one_ne_zero,?_⟩
    intro k h
    change functional q w 1 H N k = 0
    by_cases hkj : k = j
    · subst k
      have hv := paired_sum ha hz w 1 N
      rw [he,mul_zero,Finset.sum_eq_single_of_mem j hm] at hv
      · exact (mul_eq_zero.mp hv).resolve_left hj
      · intro t ht htj
        rw [hzero t (Finset.mem_erase.mpr ⟨htj,ht⟩),mul_zero]
    · exact hzero k (Finset.mem_erase.mpr ⟨hkj,h⟩)

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
