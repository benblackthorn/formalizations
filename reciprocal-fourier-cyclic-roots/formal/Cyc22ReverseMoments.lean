module

public import Cyc22ReverseHankel

/-! Extract the second moment and the odd signed moment from the very same minority layer. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open Polynomial

variable {M N : Finset F}

theorem moments (l : Layout M N) (h : SignedPencil M N 7 1) :
    (∑ x ∈ N, x^2) = (4 : F) ∧ (∑ x ∈ N, (x^3-x)) = 0 := by
  obtain ⟨A,B,ha,hb,hn,hM,hN⟩ := h
  obtain ⟨b,rfl⟩ := Polynomial.natDegree_eq_zero.mp (show B.natDegree = 0 by omega)
  have hb' : b ≠ 0 := by
    intro e
    exact hn (by rw [e,map_zero])
  have hb₂ := mul_ne_zero (by decide : (2 : F) ≠ 0) hb'
  let G : Polynomial F := (X^2-1) * (A+C b)
  have hd : G.natDegree ≤ 8 := by
    have h₀ : (X^2-1 : Polynomial F).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (by simp)
    have h₁ : (A+C b).natDegree ≤ 6 := (natDegree_add_le _ _).trans
      (by rw [natDegree_C]; omega)
    exact natDegree_mul_le_of_le h₀ h₁
  have hsmall (x : F) (hx : x ∈ N) : G.eval x = (2*b)*(x^2-1) := by
    have hy := hN x hx
    simp only [eval_C,sub_eq_zero] at hy
    simp only [G,eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_add,eval_C,hy]
    ring
  have hout (x : F) (hx : x ∉ N) : G.eval x = 0 := by
    simp only [G,eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_add]
    by_cases h₀ : x = 1
    · rw [h₀]; ring
    by_cases h₁ : x = -1
    · rw [h₁]; ring
    have hm := (Finset.mem_union.mp ((l.cover x).mpr ⟨h₀,h₁⟩)).resolve_right hx
    rw [hM x hm, mul_zero]
  constructor
  · apply sub_eq_zero.mp
    apply mul_left_cancel₀ hb₂
    calc
      _ = ∑ x ∈ N, G.eval x := by
        have he : (∑ x ∈ N, G.eval x) = ∑ x ∈ N, 2*b*(x^2-1) :=
          Finset.sum_congr rfl hsmall
        rw [he, ← Finset.mul_sum,
          Finset.sum_sub_distrib, Finset.sum_const, l.small]
        simp
      _ = ∑ x : F, G.eval x := Finset.sum_subset (Finset.subset_univ _)
        (fun x _ hx => hout x hx)
      _ = _ := by rw [field_sum G (by omega),mul_zero]
  apply mul_left_cancel₀ hb₂
  calc
    _ = ∑ x ∈ N, (X*G).eval x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [eval_mul,eval_X,hsmall x hx]
      ring
    _ = ∑ x : F, (X*G).eval x := Finset.sum_subset (Finset.subset_univ _)
      (fun x _ hx => by rw [eval_mul,hout x hx,mul_zero])
    _ = _ := by
      have hn' : (X*G).natDegree < 10 := natDegree_mul_le.trans_lt (by rw [natDegree_X]; omega)
      rw [field_sum _ hn',mul_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

end
