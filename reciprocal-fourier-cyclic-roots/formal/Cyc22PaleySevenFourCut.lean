module

import Cyc22PaleySixFieldPulse
import Cyc22SevenActual
public import Cyc22PaleySevenFourPhysical
import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
  renaming wave_nat → pulse_pow

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

theorem cut_six {q : C22ProjectiveRoot} {W : Keys} (hc : W.card = 6)
    (a b c d e f : ℂ)
    (hz : ∀ u ∈ W, a+b*capWave q u+c*capWave q u^2+d*capWave q u^3+
      e*capWave q u^4+f*capWave q u^5 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  let A := pulseBank 3 a b c d e + fourPulse 5 f
  have hv : Zeros W (ft q A) := by
    intro u hu
    have h₅ : capWave q (u*5) = capWave q u^5 := by simpa using pulse_pow q u 5
    rw [show A = pulseBank 3 a b c d e + fourPulse 5 f by rfl,ft_add,Pi.add_apply,
      pulse_read,four_pulse_ft,h₅,hz u hu]
  have hp : Within {0,1,2,3,4,5} A := by
    intro u hu
    by_contra hn
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := hn
    exact hu (by simp [A,pulseBank,fourPulse,SevenOne.point,h₀,h₁,h₂,h₃,h₄,h₅])
  have hs : ({0,1,2,3,4,5} : Keys).card ≤ W.card := by rw [hc]; decide
  have he := prime_cut hp hv hs
  have a₀ := congrFun he 0
  have b₀ := congrFun he 1
  have c₀ := congrFun he 2
  have d₀ := congrFun he 3
  have e₀ := congrFun he 4
  have f₀ := congrFun he 5
  simp +decide [A,pulseBank,fourPulse,SevenOne.point] at a₀ b₀ c₀ d₀ e₀ f₀
  exact ⟨a₀,b₀,c₀,d₀,e₀,f₀⟩

/-- Seven complex coefficients for the powers zero through five and eight. -/
structure Septet where
  /-- Coefficient of degree 0 in the seven-term complex polynomial. -/
  a : ℂ
  /-- Coefficient of degree 1 in the seven-term complex polynomial. -/
  b : ℂ
  /-- Coefficient of degree 2 in the seven-term complex polynomial. -/
  c : ℂ
  /-- Coefficient of degree 3 in the seven-term complex polynomial. -/
  d : ℂ
  /-- Coefficient of degree 4 in the seven-term complex polynomial. -/
  e : ℂ
  /-- Coefficient of degree 5 in the seven-term complex polynomial. -/
  f : ℂ
  /-- Coefficient of degree 8 in the seven-term complex polynomial. -/
  w : ℂ

namespace Septet

variable (L : Septet)

/-- Evaluation of the seven-term polynomial at the specified complex number. -/
@[expose] def value (z : ℂ) : ℂ :=
  L.a+L.b*z+L.c*z^2+L.d*z^3+L.e*z^4+L.f*z^5+L.w*z^8

/-- Signed coefficient sum with negative terms at degrees two, three and eight. -/
@[expose] def sign : ℂ := L.a+L.b-L.c-L.d+L.e+L.f-L.w

/-- At least one of the seven polynomial coefficients is nonzero. -/
@[expose] def live : Prop :=
  ¬(L.a = 0 ∧ L.b = 0 ∧ L.c = 0 ∧ L.d = 0 ∧ L.e = 0 ∧ L.f = 0 ∧ L.w = 0)

/-- Vanishing of the septet polynomial at every specified wave value. -/
@[expose] def clears (q : C22ProjectiveRoot) (W : Keys) : Prop :=
  ∀ u ∈ W, L.value (capWave q u) = 0

theorem top {q : C22ProjectiveRoot} {W : Keys} (hc : W.card = 6)
    (hl : L.live) (hz : L.clears q W) : L.w ≠ 0 := by
  intro h
  obtain ⟨ha,hb,hc',hd,he,hf⟩ := cut_six (q := q) hc L.a L.b L.c L.d L.e L.f
    (fun u hu => by
      have hv := hz u hu
      rw [value,h] at hv
      linear_combination hv)
  exact hl ⟨ha,hb,hc',hd,he,hf,h⟩

end Septet

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
