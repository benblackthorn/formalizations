module

import Cyc22SevenGauss
public import Cyc22BandEightConstantLowerRowCoordinates

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne (fifth_sign)

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open AdjFold.Twelve (opp)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)

noncomputable section

namespace BandEight.ConstantRows

attribute [local instance] primeFact

/-- Weighted cubic of the original paired terms, after only common unit
factors are removed. It uses the very same original column frame as grade two. -/
@[expose] def OppositeFrame.gradeThree {V : Shore} (w : OppositeFrame V)
    (delta y A p3 : K) : K :=
  (delta^3/6-delta*A/2-delta*y^2/2-3*p3)*w.m 3 +
    (delta*w.s*y^2/3)*w.m 2 +
    (delta*y^2*(w.s^2-4*w.p)/6)*w.m 1

theorem grade_three_factor {V : Shore} (w : OppositeFrame V)
    (delta y A p2 p3 : K) (hA : A = delta^2-y^2) (hp : p2 = 2*(y^2-delta^2)) :
    w.gradeThree delta y A p3 = (w.s*w.v)*(2*delta*p2-3*p3) := by
  obtain ⟨_, m1, m2, m3, _⟩ := w.moments
  rw [OppositeFrame.gradeThree, m1, m2, m3, hA, hp]
  have h2 : (2 : K)⁻¹ = 6 := inv_eq_of_mul_eq_one_right (by decide)
  have h3 : (3 : K)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
  have h6 : (6 : K)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
  simp only [div_eq_mul_inv, h2, h3, h6]
  ring

private theorem OppositeFrame.v_ne {V : Shore} (w : OppositeFrame V) : w.v ≠ 0 := by
  intro h
  have n : (w.s^2-w.p)*w.v ≠ 0 := w.scale_ne
  exact n (by rw [h,mul_zero])

private theorem OppositeFrame.s_ne {V : Shore} (w : OppositeFrame V) : w.s ≠ 0 := by
  have he : -w.eps ≠ 0 := by
    intro h
    apply w.v_ne
    rw [OppositeFrame.v, neg_eq_zero.mp h, mul_zero]
  have hd : w.d ∈ level w.o (-w.eps) \ keys V (opp w.beta) := by rw [w.other]; simp
  have hp := level_iff.mp (Finset.mem_sdiff.mp hd).1
  have hn : w.d - w.o ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 5 ≠ 0)] at hp
    exact he hp.symm
  have size : (level w.o (-w.eps)).card = 5 := level_size _ (hp ▸ fifth_sign _ hn)
  have card := Finset.card_sdiff_add_card_inter (level w.o (-w.eps)) (keys V (opp w.beta))
  rw [size, w.other, w.minor] at card
  have e : level w.o (-w.eps) ∩ {w.x,w.y,w.z} = ({w.x,w.y,w.z} : Finset K) := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    have h₂ : ({w.d,w.e} : Finset K).card ≤ 2 := Finset.card_le_two
    have h₃ : ({w.x,w.y,w.z} : Finset K).card ≤ 3 := Finset.card_le_three
    omega
  have h (a : K) (ha : a ∈ ({w.x,w.y,w.z} : Finset K)) : (a-w.o)^5 = -w.eps :=
    level_iff.mp (Finset.mem_inter.mp (e.symm ▸ ha :
      a ∈ level w.o (-w.eps) ∩ {w.x,w.y,w.z})).1
  have sum_ne : ∀ x y z : K, x ≠ y → x ≠ z → y ≠ z →
      x^5 = y^5 → y^5 = z^5 → x+y+z ≠ 0 := by decide +kernel
  exact sum_ne (w.x-w.o) (w.y-w.o) (w.z-w.o)
    (sub_left_inj.not.mpr w.xy) (sub_left_inj.not.mpr w.xz)
    (sub_left_inj.not.mpr w.yz) ((h _ (by simp)).trans (h _ (by simp)).symm)
    ((h _ (by simp)).trans (h _ (by simp)).symm)

/-- The remaining analytic inputs are the actual normalized grade-two and
grade-three zero equations, not a branch assumption about any affine class. -/
theorem row_p3_of_grades {V : Shore} (hV : V ∈ ConstantColumns.columns)
    (delta y A p2 p3 : K) (newton : p2 = -2*A)
    (h2 : (originalOppositeFrame hV).gradeTwo delta y A = 0)
    (h3 : (originalOppositeFrame hV).gradeThree delta y A p3 = 0) :
    3*p3 = 2*delta*p2 := by
  let w := originalOppositeFrame hV
  obtain ⟨hA, hp⟩ := row_coordinates_of_grade_two hV delta y A p2 newton h2
  change w.gradeThree delta y A p3 = 0 at h3
  rw [grade_three_factor w delta y A p2 p3 hA hp] at h3
  have eq := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero w.s_ne w.v_ne)
  linear_combination -eq

end BandEight.ConstantRows

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
