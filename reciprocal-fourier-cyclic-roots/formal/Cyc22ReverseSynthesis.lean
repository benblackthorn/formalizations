module

import Cyc22CenteredInversion
public import Cyc22ReverseWeight

/-! Synthesize the same physical dependence, using the actual complement and both signs. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter.Seed
  renaming fourier_add → ft_plus
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter.Seed
  renaming fourier_sub → ft_less
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming reverse_out → within_out

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open TwoDouble.Seed

attribute [local instance] primeFact

/-- Restriction of a signal to the selected sites, extended by zero. -/
@[expose] noncomputable def portion (M : Keys) (S : Signal) : Signal :=
  fun x => if x ∈ M then S x else 0

theorem inside (M : Keys) (S : Signal) : Within M (portion M S) := by
  intro x hx
  by_contra h
  exact hx (by simp [portion,h])

theorem pieces {M Y : Keys} {S : Signal} (z : Layout M Y) (h₁ : S 1 = 0)
    (h₂ : S (-1) = 0) : portion M S + portion Y S = S := by
  funext x
  rw [Pi.add_apply]
  by_cases hx : x ∈ M
  · have hy : x ∉ Y := Finset.disjoint_left.mp z.apart hx
    simp [portion,hx,hy]
  by_cases hy : x ∈ Y
  · simp [portion,hx,hy]
  have hh : x = 1 ∨ x = -1 := by
    by_cases hl : x = 1
    · exact Or.inl hl
    right
    by_contra hr
    exact (Finset.mem_union.mp ((z.cover x).mpr ⟨hl,hr⟩)).elim hx hy
  simp only [portion,ite_eq_right hx,ite_eq_right hy,zero_add]
  rcases hh with rfl | rfl
  · exact h₁.symm
  exact h₂.symm

theorem synthesize {q : C22ProjectiveRoot} {M Y C D : Keys} {k : F}
    (z : Layout M Y) (hk : k ≠ 0)
    {w : Signal} (h : Weight q k Cᶜ Y D w) :
    FaultAt q M Y (copy 0 k C) (copy 0 k D) := by
  let S := backward q k w
  let A := portion M S
  let B := portion Y S
  have hb : Within Y B := inside Y S
  have hs : A+B = S :=
    pieces z ((at_holes q k w).2.trans h.second) ((at_holes q k w).1.trans h.first)
  have hf (t : F) : ft q (A+B) (k*t) = 11*w t := by
    rw [hs]
    exact freq_backward q hk w t
  have ht (x : F) (hy : x ∈ Y) : backward q k w x = 1*B x := by
    simp [B,S,portion,hy]
  refine ⟨A,B,inside M S,hb,?_,?_,?_⟩
  · intro j hj
    obtain ⟨t,hC,rfl⟩ := Finset.mem_image.mp hj
    rw [zero_add,hf,within_out h.support (by simpa using hC),mul_zero]
  · intro j hj
    obtain ⟨t,hD,rfl⟩ := Finset.mem_image.mp hj
    have hc := h.residual t hD
    rw [weighted_col hb ht,one_mul] at hc
    change ft q B (k*t) - 11/2*w t = 0 at hc
    have ha := hf t
    rw [ft_plus] at ha
    rw [zero_add,ft_less]
    linear_combination ha - 2 * hc
  · rintro ⟨ha,hb'⟩
    apply h.live
    funext t
    have e := hf t
    rw [ha,hb',zero_add,ft_wave] at e
    simpa [show (11 : ℂ) ≠ 0 by norm_num] using e.symm

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
