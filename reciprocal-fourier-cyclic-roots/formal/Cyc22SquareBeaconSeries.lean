module

public import Cyc22SquareBeaconReflection

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Panel.Beacon

theorem all_frequencies {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (s : Key → ℂ) (t : Key) :
    packet q Finset.univ (recover q s) t=s t := by
  have sum : (∑ x : Key,reverseWave q s x*W q (x*t))=s t*11 := by
    calc
      _ = ∑ z : Key,packet q Finset.univ s z * W q (-t*z) := by
        apply Fintype.sum_equiv negateKey
        intro x
        change _ = packet q Finset.univ s (-x)*W q (-t*(-x))
        rw [reflect_wave,show -t*(-x)=x*t by ring]
      _ = _ := by rw [inverse_at hq,ite_eq_left (Finset.mem_univ _)]
  unfold packet recover
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,←Finset.sum_mul]
  rw [sum]
  ring

theorem on_frequencies {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {X : Finset Key} {s : Key → ℂ}
    (zero : ∀ z∈Xᶜ,reverseWave q s z=0) :
    ∀ t,packet q X (recover q s) t=s t := by
  intro t
  refine Eq.trans ?_ (all_frequencies hq s t)
  unfold packet
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ h
  rw [recover,zero x (Finset.mem_compl.mpr h),zero_div,zero_mul]

end Panel.Beacon

end Singleton

end Regular

end Grading

end Cyc22.Rect
