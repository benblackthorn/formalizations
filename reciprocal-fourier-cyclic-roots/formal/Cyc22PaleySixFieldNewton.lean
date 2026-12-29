module

public import Cyc22PaleySixFieldVieta
public import Cyc22PaleySixFieldForce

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

theorem n1 : r.sym1 id = r.power 1 := by simp [sym1,power]

theorem n2 : 2*r.sym2 id = r.sym1 id*r.power 1-r.power 2 := by
  simp only [sym1,sym2,power,id_eq]
  ring

theorem n3 : 3*r.sym3 id = r.sym2 id*r.power 1-r.sym1 id*r.power 2+r.power 3 := by
  simp only [sym1,sym2,sym3,power,id_eq]
  ring

theorem n4 : 4*r.sym4 id =
    r.sym3 id*r.power 1-r.sym2 id*r.power 2+r.sym1 id*r.power 3-r.power 4 := by
  simp only [sym1,sym2,sym3,sym4,power,id_eq]
  ring

theorem n5 : 5*r.sym5 id =
    r.sym4 id*r.power 1-r.sym3 id*r.power 2+r.sym2 id*r.power 3-
      r.sym1 id*r.power 4+r.power 5 := by
  simp only [sym1,sym2,sym3,sym4,sym5,power,id_eq]
  ring

theorem zero_three (h₁ : r.power 1 = 0) (h₃ : r.power 3 = 0) :
    r.sym3 id = 0 := by
  apply mul_left_cancel₀ (show (3 : F) ≠ 0 by decide)
  rw [n3,n1,h₁,h₃]
  ring

theorem radius {q : C22ProjectiveRoot}
    (h : readAt (capWave q) r.rising = readAt (capWave q) r.falling) :
    0 ∈ r.keys ∧ ∀ x ∈ r.keys, -x ∈ r.keys := by
  obtain ⟨h₁,h₃,h₅⟩ := r.step_force h
  have hv := r.zero_three h₁ h₃
  have hw : r.sym5 id = 0 := by
    apply mul_left_cancel₀ (show (5 : F) ≠ 0 by decide)
    rw [n5,n1,h₁,h₃,h₅,hv]
    ring
  constructor
  · rw [← field_zero,via,n1,h₁,hv,hw]
    ring
  · intro x hx
    rw [← field_zero,via,n1,h₁,hv,hw] at hx ⊢
    calc
      _ = -(x^5 - 0*x^4 + r.sym2 id*x^3 - 0*x^2 + r.sym4 id*x - 0) := by ring
      _ = 0 := by rw [hx,neg_zero]

end SixField.Five

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
