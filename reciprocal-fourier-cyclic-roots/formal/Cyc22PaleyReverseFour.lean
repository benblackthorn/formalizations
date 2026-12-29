module

public import Cyc22PaleyReverseAxes
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {C : Keys} {L : Signal} {p t u w : F}

theorem reverse_four (hz : Zeros C (ft q L)) (hp : p ∈ Cᶜ)
    (e : (Cᶜ).erase p = {t,u,w}) (htu : t ≠ u) (htw : t ≠ w) (huw : u ≠ w) (i : F) :
    reverseRaw q L t i = probe q L t i p + (ft q L t +
      (probe q L t i u + probe q L t i w)) := by
  have he : (∑ j ∈ Cᶜ, probe q L t i j) = ∑ j : F, probe q L t i j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hm : j ∈ C := by
      by_contra hn
      exact hj (Finset.mem_compl.mpr hn)
    rw [probe,hz j hm,zero_mul]
  have ht : t ∉ ({u,w} : Keys) := by simp [htu,htw]
  have hu : u ∉ ({w} : Keys) := by simp [huw]
  rw [← reverse_probe,← he,← Finset.add_sum_erase _ _ hp,e,
    Finset.sum_insert ht,Finset.sum_insert hu,Finset.sum_singleton]
  rw [show probe q L t i t = ft q L t by
    rw [probe,sub_self,zero_mul,capWave_zero,mul_one]]

/-- Character at a product minus one. -/
@[expose] def reverseStep (q : C22ProjectiveRoot) (x a : F) : ℂ :=
  capWave q (x*a) - 1

theorem reverse_difference (q : C22ProjectiveRoot) (L : Signal) (t i h p : F) :
    probe q L t i p - probe q L t h p =
      probe q L t h p * reverseStep q (i-h) (t-p) := by
  unfold probe reverseStep
  rw [mul_sub,mul_one,mul_assoc,← capWave_add,show (t-p)*h+(i-h)*(t-p) = (t-p)*i by ring]

/-- Linear combination of three reverse character differences. -/
@[expose] def reverseLine (q : C22ProjectiveRoot) (a b c : F) (α β γ : ℂ) (x : F) : ℂ :=
  α * reverseStep q x a + β * reverseStep q x b + γ * reverseStep q x c

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
