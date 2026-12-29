module

public import Cyc22RestCubicTrace

/-! Separate both levels of a common depressed cubic without testing labels. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed

attribute [local instance] primeFact

theorem distinct_pair {B C D : F} (h : C ≠ D) (hc : away B C = 0)
    (he : driven B C = 0) (hf : driven B D = 0) :
    D = -C ∧ B ≠ 0 ∧ C ≠ 0 ∧ C^2 = 4*B^3 := by
  unfold driven at he hf
  have hb : B ≠ 0 := by
    intro hu
    rw [hu] at he
    exact (by decide : (-(0:F)^5+6*0^2*0^2-1) ≠ 0) (by simp at he)
  have hs : (6*B^2)*(C-D)*(C+D) = 0 := by
    calc
      _ = (-B^5+6*B^2*C^2-1) - (-B^5+6*B^2*D^2-1) := by ring
      _ = 0 := by rw [he, hf, sub_self]
  have hz := (mul_eq_zero.mp hs).resolve_left
    (mul_ne_zero (mul_ne_zero (by decide : (6 : F) ≠ 0) (pow_ne_zero _ hb))
      (sub_ne_zero.mpr h))
  have hd : D = -C := by
    calc
      D = (C+D)-C := by ring
      _ = -C := by rw [hz, zero_sub]
  have hC : C ≠ 0 := by
    intro heq
    exact h (by rw [hd, heq, neg_zero])
  exact ⟨hd, hb, hC, sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hC)⟩

theorem recover_scale {B C : F} (hb : B ≠ 0) (hc : C ≠ 0)
    (h : C^2 = 4*B^3) : ∃ l : F, l ≠ 0 ∧ B = 4*l^2 ∧ C = 5*l^3 := by
  let l := 3*C/B
  have hl : l ≠ 0 := div_ne_zero (mul_ne_zero (by decide : (3:F) ≠ 0) hc) hb
  have ht : l*B = 3*C := div_mul_cancel₀ _ hb
  have he : B = 4*l^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hb)
    calc
      B*B^2 = (4*3^2*4)*B^3 := by rw [show (4*3^2*4:F) = 1 by decide]; ring
      _ = 4*3^2*(4*B^3) := by ring
      _ = 4*(l*B)^2 := by rw [ht, mul_pow, h]; ring
      _ = (4*l^2)*B^2 := by ring
  refine ⟨l, hl, he, ?_⟩
  apply mul_left_cancel₀ (by decide : (4:F) ≠ 0)
  calc
    4*C = (5*3)*C := by rw [show (5*3:F) = 4 by decide]
    _ = 5*(l*B) := by rw [ht]; ring
    _ = 4*(5*l^3) := by rw [he]; ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
