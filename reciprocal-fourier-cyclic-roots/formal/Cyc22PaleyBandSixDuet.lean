module

public import Cyc22PaleyBandSixWave

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

/-- Sum of the two weighted wings at the specified directions. -/
@[expose] def duet (q : C22ProjectiveRoot) (z k : F) (t : ℂ) (i j : Fin 5)
    (x y : ℂ) : Signal := wing q z k t i x + wing q z k t j y

/-- One equation on two coefficients, including the zero equation. -/
theorem two_slots (a b : ℂ) : ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ x*a + y*b = 0 := by
  by_cases h : b = 0
  · exact ⟨0,1,.inr one_ne_zero,by rw [h]; ring⟩
  · exact ⟨b,-a,.inl h,by ring⟩

variable (q : C22ProjectiveRoot) (z k r : F) (t : ℂ)
variable (i j : Fin 5) (x y c : ℂ)

theorem duet_wave :
    ft q (duet q z k t i j x y) (k+r) =
      capWave q (r*z) * (x * score q t i r + y * score q t j r) := by
  rw [duet,ft_add,Pi.add_apply,wing_wave,wing_wave,mul_add]

theorem duet_within : Within (arms z i j) (duet q z k t i j x y) := by
  intro a ha
  by_cases h : wing q z k t i x a = 0
  · refine Finset.mem_union.mpr (.inr (wing_within q z k t j y _ ?_))
    intro h'
    exact ha (by rw [duet,Pi.add_apply,h,h',add_zero])
  · exact Finset.mem_union.mpr (.inl (wing_within q z k t i x a h))

theorem joined_within :
    Within (insert z (arms z i j)) (tip q z k 0 c + duet q z k t i j x y) := by
  intro a ha
  by_cases h : tip q z k 0 c a = 0
  · refine Finset.mem_insert.mpr (.inr (duet_within q z k t i j x y a ?_))
    intro h'
    exact ha (by rw [Pi.add_apply,h,h',add_zero])
  · exact Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp (centre_within q z k c a h)))

theorem duet_ne (h : i ≠ j) (hn : x ≠ 0 ∨ y ≠ 0)
    (D : Signal) (hi : D (z+fourRay i) = 0) (hj : D (z+fourRay j) = 0) :
    D + duet q z k t i j x y ≠ 0 := by
  intro hz
  rcases hn with hx|hy
  · have h₀ : wing q z k t j y (z+fourRay i) = 0 := by
      by_contra he
      exact Finset.disjoint_left.mp (four_pair_disjoint z h)
        (Finset.mem_insert_self _ _) (wing_within q z k t j y _ he)
    have hv := congrFun hz (z+fourRay i)
    simp only [duet,Pi.add_apply,hi,h₀,add_zero,zero_add,Pi.zero_apply] at hv
    exact hx (read_wing q z k t i x hv)
  · have h₀ : wing q z k t i x (z+fourRay j) = 0 := by
      by_contra he
      exact Finset.disjoint_left.mp (four_pair_disjoint z h)
        (wing_within q z k t i x _ he) (Finset.mem_insert_self _ _)
    have hv := congrFun hz (z+fourRay j)
    simp only [duet,Pi.add_apply,hj,h₀,zero_add,Pi.zero_apply] at hv
    exact hy (read_wing q z k t j y hv)

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
