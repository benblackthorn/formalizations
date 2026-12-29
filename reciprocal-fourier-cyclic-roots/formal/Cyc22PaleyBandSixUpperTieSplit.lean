module

import Cyc22PaleyBandSixUpperScalePair
public import Cyc22PaleyBandSixUpperTieQuotient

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

namespace Upper

open IntegralJet

namespace Tied

variable {M : Keys} {m b d : F}

theorem nonzero_mean (hn : m ≠ 0) (hm : M.card = 5)
    (h : Quintic M m 0 b (6*m*b) d) : d = 0 ∧ b = 5*m^3 := by
  obtain ⟨h₀,h₄⟩ := divider_cut m b d hm h
  have eq := fourth_cut m b d hn h₄
  have hd : d = 0 := by
    by_contra he
    have hu := (mul_eq_zero.mp h₀).resolve_left he
    have hv : m^6+b^2 = 2*m*d := by
      apply sub_eq_zero.mp
      rw [← hu]
      refine Reduce.eleven (2*m^3*b) ?_
      rw [c₀]
      ring
    apply Reduce.squares_ne (x := 10*b+8*m^3)
      (mul_ne_zero (by decide : (2:F) ≠ 0) (pow_ne_zero 3 hn))
    calc
      _ = -(2*m^3)^2 + 20*(2*((m^3+2*b)^2-3*m*d)-3*(m^6+b^2-2*m*d)) := by
        refine Reduce.eleven (8*m^6) ?_
        ring
      _ = _ := by rw [eq,hv]; ring
  rw [hd,mul_zero] at eq
  have ht : m^3+2*b = 0 := by
    by_contra he
    exact pow_ne_zero 2 he eq
  refine ⟨hd,?_⟩
  apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
  calc
    _ = m^3+2*b+2*(5*m^3) := by
      refine Reduce.eleven (-m^3) ?_
      ring
    _ = _ := by rw [ht,zero_add]

theorem factor (r x : F) :
    x*(x-r)*(x-2*r)*(x-4*r)*(x+2*r) =
    x^5-(5*r)*x^4+5*(5*r)^3*x^2+6*(5*r)*(5*(5*r)^3)*x := by
  refine Reduce.eleven (-55*r^3*x^2-1706*r^4*x) ?_
  ring

theorem progression (hn : m ≠ 0) (hm : M.card = 5) (h : Quintic M m 0 b (6*m*b) d) :
    ∃ r : F, r ≠ 0 ∧
      ∀ x ∈ M, x = 0 ∨ x = r ∨ x = 2*r ∨ x = 4*r ∨ x = -2*r := by
  obtain ⟨rfl,rfl⟩ := nonzero_mean hn hm h
  let r := m/5
  have hr : 5*r = m := by dsimp [r]; rw [mul_comm,div_mul_cancel₀ _ (by decide)]
  refine ⟨r,div_ne_zero hn (by decide),?_⟩
  intro x hx
  have e : x*(x-r)*(x-2*r)*(x-4*r)*(x+2*r) = 0 := by rw [factor,hr,h x hx]; ring
  simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at e
  rcases e with (((h₁|h₁)|h₁)|h₁)|h₁
  · exact .inl h₁
  · exact .inr (.inl h₁)
  · exact .inr (.inr (.inl h₁))
  · exact .inr (.inr (.inr (.inl h₁)))
  · exact .inr (.inr (.inr (.inr (h₁.trans (by ring)))))

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
