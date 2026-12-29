module

public import Cyc22DigitsLabelCentralFlatNormalized
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem affine_spot (c d i : F) :
    (∑ r : F, spot (c+r*d) i) = if d = 0 then (11 : ℤ)*spot c i else 1 := by
  by_cases hd : d = 0
  · simp only [hd,mul_zero,add_zero,Finset.sum_const,Finset.card_univ,ZMod.card,
      ite_true,nsmul_eq_mul]; norm_num
  have he : c+(i-c)/d*d = i := by rw [div_mul_cancel₀ _ hd]; ring
  rw [ite_eq_right hd,Finset.sum_eq_single_of_mem ((i-c)/d) (Finset.mem_univ _)]
  · rw [he,spot,ite_eq_left rfl]
  · intro r _ hr
    have hn : c+r*d ≠ i := fun h =>
      hr (mul_right_cancel₀ hd (add_left_cancel (h.trans he.symm)))
    rw [spot,ite_eq_right hn]

theorem drift_all (x i : F) :
    drift Finset.univ x i =
      (if x = 0 then 11*spot 0 i else 1) - (if x = 1 then 11*spot 1 i else 1) := by
  have h := affine_spot 0 x i
  simp only [zero_add] at h
  simp only [drift_value,Finset.sum_sub_distrib,h,affine_spot,sub_eq_zero]

theorem ends_distinct {C : Keys} (hc : (0 : F) ∉ C) :
    stencil C 0 1 = -1 ∧ stencil C 1 0 = 1 := by
  have hz : drift C 0 1 = 0 := by
    rw [drift_value]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hn : 1+a*(0-1) ≠ (1 : F) := by
      intro h
      have h₀ : a = 0 := by simpa using h
      exact hc (h₀ ▸ ha)
    rw [mul_zero,spot,spot,ite_eq_right zero_ne_one,ite_eq_right hn,sub_zero]
  have ho : drift C 1 0 = 0 := by
    rw [drift_value]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hn : a ≠ 0 := fun h => hc (h ▸ ha)
    rw [sub_self,mul_zero,add_zero,mul_one,spot,spot,ite_eq_right hn,
      ite_eq_right one_ne_zero,sub_zero]
  constructor <;>
    simp only [stencil,Pi.sub_apply,Pi.add_apply,hz,ho,drift_all] <;> norm_num [spot]

/-- Residue distinct from both zero and one. -/
abbrev Ordinary (x : F) : Prop := x ≠ 0 ∧ x ≠ 1

theorem interior {x : F} (hx : Ordinary x) (C : Keys) (i : F) :
    stencil C x i = -2 * drift C x i := by
  rw [stencil,Pi.sub_apply,Pi.add_apply,drift_all,ite_eq_right hx.1,ite_eq_right hx.2]
  ring

theorem no_repeated_start {C : Keys} (hc : (0 : F) ∉ C) {x : F} (hx : x ≠ 0) :
    stencil C 0 ≠ stencil C x := by
  intro he
  have h := congrFun he 1
  rw [(ends_distinct hc).1] at h
  by_cases hx' : x = 1
  · rw [hx',stencil,Pi.sub_apply,Pi.add_apply,drift_all,ite_eq_right one_ne_zero,
      ite_eq_left rfl,spot,ite_eq_left rfl] at h
    omega
  · rw [interior ⟨hx,hx'⟩] at h
    omega

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
