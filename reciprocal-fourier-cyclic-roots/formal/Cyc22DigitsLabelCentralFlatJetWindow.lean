module

public import Cyc22DigitsLabelCentralFlatJetProfile
public import Mathlib.Order.Interval.Finset.Nat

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

variable {a b : CoeffRow} {k r s t l u v w : F}
variable (p : Profile a k r s t) (q : Profile b l u v w)

theorem Profile.low (h : Profile a k r s t) {i : ℕ} (hi : i < 3) : sample a i = 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact h.zero
  · exact h.one
  · exact h.two

include p q

theorem window (j : ℕ) :
    sample (conv a b) j =
      ∑ i ∈ Finset.Icc 3 (j-3), sample a i * sample b (j-i) * j.choose i := by
  rw [sample_conv]
  symm
  apply Finset.sum_subset
  · intro i hi
    rw [Finset.mem_range]
    rw [Finset.mem_Icc] at hi
    omega
  · intro i hi hn
    rw [Finset.mem_Icc] at hn
    by_cases h : i < 3
    · rw [p.low h,zero_mul,zero_mul]
    · rw [q.low (show j-i < 3 by omega),mul_zero,zero_mul]

theorem window_six : sample (conv a b) 6 = 20*k*l := by
  rw [window p q,show Finset.Icc 3 (6-3 : ℕ) = {3} by decide,Finset.sum_singleton,
    show (6 : ℕ)-3 = 3 by decide,p.three,q.three,show Nat.choose 6 3 = 20 by decide]
  norm_num; ring

theorem window_seven : sample (conv a b) 7 = 140*(r+u)*k*l := by
  rw [window p q,show Finset.Icc 3 (7-3 : ℕ) = {3,4} by decide,Finset.sum_pair (by decide)]
  norm_num [p.three,p.four,q.three,q.four,
    show Nat.choose 7 3 = 35 by decide,show Nat.choose 7 4 = 35 by decide]; ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
