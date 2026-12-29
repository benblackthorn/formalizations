module

public import Cyc22PaleyBandSevenSingleEntrance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

open Polynomial IntegralJet

variable {K H N : Keys} {u : IntegralDual K} {b : F[X]} {v : ↥H → F[X]}

/-- The two sums use exactly the same lifted coefficients at grade j.
Only the aggregate N sum carries the distinguished constant b. -/
@[expose] def mixAt (N : Keys) (b : F[X]) (v : ↥H → F[X]) (n j : ℕ) :=
  (∑ t ∈ N, t^n*b.coeff j) + ∑ t : ↥H, t.val^n*(v t).coeff j

theorem mix_recur {A B C : F} (hh : ∀ x ∈ H, weight A B C x = 0)
    (N : Keys) (b : F[X]) (v : ↥H → F[X]) (n j : ℕ) :
    mixAt N b v (n+4) j + A*mixAt N b v (n+2) j +
      B*mixAt N b v (n+1) j + C*mixAt N b v n j = b.coeff j * mu A B C N n := by
  have h₁ : (∑ t ∈ N, t^(n+4)*b.coeff j) + A*(∑ t ∈ N, t^(n+2)*b.coeff j) +
      B*(∑ t ∈ N, t^(n+1)*b.coeff j) + C*(∑ t ∈ N, t^n*b.coeff j) =
      b.coeff j * mu A B C N n := by
    simp only [mu,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [weight,pow_add]
    ring
  have h₂ : (∑ t : ↥H, t.val^(n+4)*(v t).coeff j) +
      A*(∑ t : ↥H, t.val^(n+2)*(v t).coeff j) +
      B*(∑ t : ↥H, t.val^(n+1)*(v t).coeff j) +
      C*(∑ t : ↥H, t.val^n*(v t).coeff j) = 0 := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun t _ => ?_
    calc
      _ = t.val^n*weight A B C t.val*(v t).coeff j := by
        simp only [weight,pow_add]
        ring
      _ = 0 := by rw [hh _ t.property,mul_zero,zero_mul]
  unfold mixAt
  linear_combination h₁ + h₂

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
