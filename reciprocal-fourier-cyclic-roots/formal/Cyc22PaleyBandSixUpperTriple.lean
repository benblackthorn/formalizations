module

public import Cyc22PaleyBandSixUpperCubic
public import Cyc22PaleyBandSixCubicCentres
import Mathlib.Data.Finset.Card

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

namespace Reduce

variable {P N : Keys} {u w : F}

theorem coefficients (h : Cubic.tripleAt 0 P) : ∃ u w, Three P u w := by
  obtain ⟨x,y,z,hz,e⟩ := Cubic.read h
  refine ⟨x*y+x*z+y*z,x*y*z,h.1,?_⟩
  intro s hs
  rw [e] at hs
  simp only [zero_add,Finset.mem_insert,Finset.mem_singleton] at hs
  have e' : (s-x)*(s-y)*(s-z) = 0 := by
    rcases hs with rfl|rfl|rfl <;> simp
  calc
    _ = (s-x)*(s-y)*(s-z)+(x+y+z)*s^2 := by ring
    _ = 0 := by rw [e',hz]; ring

theorem roots_unique (hp : Three P u w) (hn : Three N u w) : P = N := by
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [hp.size,hn.size])
  intro v hv
  by_contra he
  have hs : (insert v N).card = 4 := by
    rw [Finset.card_insert_of_notMem he,hn.size]
  let f : ℕ → F := fun i => if i = 0 then -w else if i = 1 then u
    else if i = 2 then 0 else 1
  have p := recover hs f (by
    intro x hx
    have h : x^3+u*x-w = 0 := by
      rcases Finset.mem_insert.mp hx with ex|h
      · rw [ex]
        exact hp.root v hv
      · exact hn.root x h
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,mul_one]
    change -w+u*x+0*x^2+1*x^3 = 0
    calc
      _ = x^3+u*x-w := by ring
      _ = 0 := h)
  exact one_ne_zero (p 3 (by decide) : (1:F) = 0)

/-- X^11−X at the same three roots. Its quadratic coefficient
forces a relation between the two free coefficients. -/
theorem product_relation (hp : Three P u w) : w = 0 ∨ w^2 = 4*u^3 := by
  let P₀ := u^4*w-3*u*w^3
  let P₁ := 6*u^2*w^2-u^5-1
  let Q := fun x : F =>
    x^8-u*x^6+w*x^5+u^2*x^4-2*u*w*x^3+(w^2-u^3)*x^2+3*u^2*w*x+u^4-3*u*w^2
  have e := quadratic_cut hp.size P₀ P₁ (w*(w^2-4*u^3)) (by
    intro x hx
    calc
      _ = x^11-x-Q x*(x^3+u*x-w) := by dsimp [P₀,P₁,Q]; ring
      _ = 0 := by rw [hp.root x hx,(show ∀ t : F, t^11 = t by decide) x]; ring)
  exact (mul_eq_zero.mp e.2.2).imp_right sub_eq_zero.mp

end Reduce

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
