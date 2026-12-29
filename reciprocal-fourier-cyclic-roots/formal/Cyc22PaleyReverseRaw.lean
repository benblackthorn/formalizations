module

public import Cyc22PaleyReverseOnly
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Modulated amplitude multiplied by eleven. -/
@[expose] def reverseRaw (q : C22ProjectiveRoot) (L : Signal) (t i : F) : ℂ :=
  L i * capWave q (t*i) * 11

/-- The missing sites and the pivot are recovered on the same
positive transform; there is no scaling or permutation of the words. -/
theorem reverse_probe (q : C22ProjectiveRoot) (L : Signal) (t i : F) :
    (∑ r : F, probe q L t i r) = reverseRaw q L t i := by
  have hw (r u : F) :
      L u * capWave q (r*u) * capWave q ((t-r)*i) =
      L u * capWave q (t*i) * capWave q (r*(u-i)) := by
    rw [mul_assoc,mul_assoc,← capWave_add,← capWave_add,
      show r*u+(t-r)*i = t*i+r*(u-i) by ring]
  simp only [probe,ft_wave,Finset.sum_mul,hw]
  rw [Finset.sum_comm]
  calc
    _ = ∑ r : F, L i * capWave q (t*i) * capWave q (r*(i-i)) := by
      refine Finset.sum_eq_single i ?_ (fun hn => (hn (Finset.mem_univ _)).elim)
      intro u _ hu
      rw [← Finset.mul_sum,capWave_sum q (sub_ne_zero.mpr hu),mul_zero]
    _ = reverseRaw q L t i := by
      simp only [sub_self,mul_zero,capWave_zero,mul_one,Finset.sum_const,Finset.card_univ,
        ZMod.card,nsmul_eq_mul,reverseRaw]
      ring

theorem reverse_pivot {q : C22ProjectiveRoot} {L : Signal} {C : Keys}
    (ha : L ≠ 0) (hz : Zeros C (ft q L)) : ∃ p ∈ Cᶜ, ft q L p ≠ 0 := by
  by_contra hn
  apply ha
  funext i
  change L i = 0
  have he : (∑ r : F, probe q L 0 i r) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    have hf : ft q L r = 0 := by
      by_contra hm
      exact hn ⟨r,Finset.mem_compl.mpr (fun hr => hm (hz r hr)),hm⟩
    rw [probe,hf,zero_mul]
  rw [reverse_probe,reverseRaw,zero_mul,capWave_zero,mul_one] at he
  exact (mul_eq_zero.mp he).resolve_right (by norm_num)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
