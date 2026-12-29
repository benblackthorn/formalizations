module

public import Cyc22PaleySixFieldConv
public import Cyc22PaleySixFieldIndex1
public import Cyc22PaleySixFieldIndex2
public import Cyc22PaleySixFieldIndex3
public import Cyc22PaleySixFieldIndex4
public import Cyc22PaleySixFieldIndex5

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField.Five

variable (r : Five)

theorem step_first :
    jet 1 r.rising - jet 1 r.falling = -4*r.power 1 := by
  simp only [rising,falling,jet_append,jet_one_1,jet_two_1,jet_three_1,
    jet_four_1,jet_five_1]
  simp only [power,jet,readAt]
  ring

theorem step_third :
    jet 3 r.rising - jet 3 r.falling =
      4*r.power 3 - 6*r.power 1*r.power 2 - 2*r.power 1^3 := by
  simp only [rising,falling,jet_append,jet_one_3,jet_two_3,jet_three_3,
    jet_four_3,jet_five_3]
  simp only [jet,readAt]
  ring

private theorem step_pairs :
    jet 5 r.two = -11*r.power 5 + 5*r.power 1*r.power 4 + 10*r.power 2*r.power 3 := by
  simp only [jet,two,readAt,power]
  ring

private theorem step_complements (h : r.power 1 = 0) :
    jet 5 r.three + jet 5 r.two = 0 ∧ jet 5 r.four + jet 5 r.one = 0 := by
  have he : r.e = -(r.a+r.b+r.c+r.d) := by
    simp only [power,pow_one] at h
    linear_combination h
  constructor
  all_goals
    simp only [jet,one,two,three,four,readAt,he]
    ring

theorem step_fifth (h : r.power 1 = 0) :
    jet 5 r.rising - jet 5 r.falling = -20*r.power 5 + 20*r.power 2*r.power 3 := by
  have h₀ : jet 5 [0] = 0 := by simp [jet,readAt]
  have h₁ : jet 5 r.one = r.power 5 := by simp only [jet,readAt,one,power]; ring
  have h₅ : jet 5 r.five = 0 := by
    simp only [power,pow_one] at h
    simp [jet,five,readAt,h]
  obtain ⟨h₂,h₄⟩ := r.step_complements h
  have hx := r.step_pairs
  rw [h,mul_zero,zero_mul] at hx
  simp only [rising,falling,jet_append,h₀,h₅]
  linear_combination 2*h₁ + 2*hx - h₂ - h₄

end SixField.Five

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
