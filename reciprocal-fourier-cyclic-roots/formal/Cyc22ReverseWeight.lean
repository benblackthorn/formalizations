module

import Cyc22CenteredInversion
public import Cyc22ReverseTwoHoles
public import Cyc22ReverseHoles

/-! From a true two-sign dependence to a single nonzero quotient weight. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter.Seed
  renaming fourier_add → ft_plus
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter.Seed
  renaming fourier_sub → ft_less

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open TwoDouble.Seed

attribute [local instance] primeFact

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming reverse_out → within_out

theorem hole_values {M Y : Keys} {A B : Signal}
    (z : Layout M Y) (ha : Within M A) (hb : Within Y B) :
    (A+B) 1 = 0 ∧ (A+B) (-1) = 0 := by
  have v (x : F) (hn : x ∉ M ∪ Y) : (A+B) x = 0 := by
    have hx : x ∉ M := fun h => hn (Finset.mem_union_left _ h)
    have hy : x ∉ Y := fun h => hn (Finset.mem_union_right _ h)
    rw [Pi.add_apply,within_out ha hx,within_out hb hy,add_zero]
  exact ⟨v 1 (fun h => ((z.cover _).mp h).1 rfl),
    v (-1) (fun h => ((z.cover _).mp h).2 rfl)⟩

theorem weighted {q : C22ProjectiveRoot} {M Y C D : Keys} {k : F}
    (z : Layout M Y) (hk : k ≠ 0)
    (h : FaultAt q M Y (copy 0 k C) (copy 0 k D)) :
    ∃ w : Signal, Weight q k Cᶜ Y D w := by
  obtain ⟨A,B,h⟩ := h
  let w := freq q k (A+B)
  have hv (x : F) : backward q k w x = 11*(A+B) x := backward_freq q hk _ _
  have hm (x : F) (hx : x ∈ Y) : (A+B) x = B x := by
    have hn : x ∉ M := fun h' => Finset.disjoint_left.mp z.apart h' hx
    rw [Pi.add_apply,within_out h.left hn,zero_add]
  have ht (x : F) (hx : x ∈ Y) : backward q k w x = 11*B x := by rw [hv,hm x hx]
  have ho := hole_values z h.left h.right
  refine ⟨w,?_,?_,?_,?_,?_⟩
  · intro hw
    have hs : A+B = 0 := by
      funext x
      have hx := hv x
      rw [hw] at hx
      simpa [backward, show (11 : ℂ) ≠ 0 by norm_num] using hx.symm
    have hb : B = 0 := by
      funext x
      by_cases hx : x ∈ Y
      · rw [← hm x hx, hs]
      exact within_out h.right hx
    rw [hb,add_zero] at hs
    exact h.nontrivial ⟨hs,hb⟩
  · intro e he
    apply Finset.mem_compl.mpr
    intro hc
    exact he (h.plus _ (Finset.mem_image.mpr ⟨e,hc,zero_add _⟩))
  · rw [← (at_holes q k w).1,hv,ho.2,mul_zero]
  · rw [← (at_holes q k w).2,hv,ho.1,mul_zero]
  · intro t hD
    have hm' : ft q (A-B) (k*t) = 0 :=
      h.minus _ (Finset.mem_image.mpr ⟨t,hD,zero_add _⟩)
    rw [ft_less] at hm'
    rw [weighted_col h.right ht]
    change 11*ft q B (k*t) - 11/2*ft q (A+B) (k*t) = 0
    rw [ft_plus]
    linear_combination (-11/2) * hm'

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
