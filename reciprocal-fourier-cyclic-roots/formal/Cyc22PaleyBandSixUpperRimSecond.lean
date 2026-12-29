module

public import Cyc22PaleyBandSixUpperRimSigned
public import Cyc22PaleyBandSixUpperTieHead
public import Cyc22PaleyBandSixUpperTape
import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → short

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

namespace Rim

open Tied

variable {P : Keys} {s A B m a b c d : F} {f g : Tape}

/-- Sextic relation on the panel together with the short set. -/
abbrev SignedSix (P : Keys) (s A B : F) :=
  Six (P ∪ short) (-s) (A-1) (2*s) (B-A) (-s) (-B)

theorem joint (hp : P.card = 4) (hd : Disjoint P short) (p : Quartic P s A s B) :
    SignedSix P s A B := by
  refine ⟨by rw [Finset.card_union_of_disjoint hd,hp]; decide,?_⟩
  intro x hx
  calc
    _ = (x^4-s*x^3+A*x^2+s*x+B)*(x^2-1) := by ring
    _ = 0 := by
      rcases Finset.mem_union.mp hx with hx|hx
      · rw [p x hx]
        ring
      · simp only [short,Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> ring

theorem order_two (v : Initial f s A B) (h : FiveLaw P short 0 a b c d f g) :
    f 2 5 = 5*a*s*f 0 4 ∧ f 2 6 = 4*a*f 0 4 := by
  constructor
  · have e := h.x.step 2 (by decide) 5 (by decide) (by decide)
    change 10*f 2 5 = 0*(2*f 1 4)-a*(6*f 0 3)-b*0-c*0-d*0 at e
    apply mul_left_cancel₀ (by decide : (10:F) ≠ 0)
    rw [e,v.terms.three]
    refine Reduce.eleven (-4*a*s*f 0 4) ?_
    ring
  · have e := h.x.step 2 (by decide) 6 (by decide) (by decide)
    change 5*f 2 6 = 0*(10*f 1 5)-a*(2*f 0 4)-b*0-c*0-d*0 at e
    apply mul_left_cancel₀ (by decide : (5:F) ≠ 0)
    rw [e]
    refine Reduce.eleven (-2*a*f 0 4) ?_
    ring

theorem order_two_cut (j : SignedSix P s A B) (v : Initial f s A B)
    (h : FiveLaw P short m a b c d f g) : m = 0 ∧ (a = 0 ∨ s = 0) := by
  have hm := top_centre j h v.lead
  subst m
  obtain ⟨h₅,h₆⟩ := order_two v h
  have he := (project j h 2 (by decide) (by decide)).c5
  simp only [r5,u6,u7,u8,u9,h.x.far 2 7 (by decide),h.x.far 2 8 (by decide),
    h.x.far 2 9 (by decide),h₅,h₆,mul_zero,sub_zero] at he
  have hz : (9*f 0 4)*(a*s) = 0 := by rw [← he]; ring
  exact ⟨rfl,mul_eq_zero.mp
    ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by decide) v.lead))⟩

end Rim

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
