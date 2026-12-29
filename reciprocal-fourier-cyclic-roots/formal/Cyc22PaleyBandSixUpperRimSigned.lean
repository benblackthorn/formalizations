module

public import Cyc22PaleyBandSixUpperRimLayers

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

variable {P : Keys} {s A t B m a b c d : F} {f g : Tape}

theorem compare_short (v : Values f s A t B) (h : FiveLaw P short m a b c d f g) :
    (1-s+A+t+B)*f 0 4 = 2 ∧ (1+s+A-t+B)*f 0 4 = 2 := by
  have hplus := (initial h).2 1 (by decide)
  have hminus := (initial h).2 (-1) (by decide)
  constructor
  · calc
      _ = low f 1-1+2 + (B*f 0 4 - (f 0 0+1)) := by rw [low,v.one,v.two,v.three]; ring
      _ = _ := by rw [hplus,v.base]; ring
  · calc
      _ = low f (-1)-1+2 + (B*f 0 4 - (f 0 0+1)) := by rw [low,v.one,v.two,v.three]; ring
      _ = _ := by rw [hminus,v.base]; ring

/-- Initial tape identities and nonvanishing constraints for the rim calculation. -/
structure Initial (f : Tape) (s A B : F) : Prop where
  terms : Values f s A s B
  lead : f 0 4 ≠ 0
  unit : 1+A+B ≠ 0
  base : 2*f 0 0 = (B-1-A)*f 0 4

theorem sign_cut (hp : P.card = 4) (p : Quartic P s A t B)
    (h : FiveLaw P short m a b c d f g) : t = s ∧ Initial f s A B := by
  have v := compare hp p h
  obtain ⟨u,w⟩ := compare_short v h
  have h₂ : (2:F) ≠ 0 := by decide
  have hl : f 0 4 ≠ 0 := by
    intro he
    rw [he,mul_zero] at u
    exact h₂ u.symm
  have ht : t = s := by
    apply mul_left_cancel₀ h₂
    calc
      _ = (1-s+A+t+B)-(1+s+A-t+B)+2*s := by ring
      _ = _ := by rw [mul_right_cancel₀ hl (u.trans w.symm),sub_self,zero_add]
  subst t
  rw [show 1-s+A+s+B = 1+A+B by ring] at u
  refine ⟨rfl,v,hl,?_,?_⟩
  · intro he
    rw [he,zero_mul] at u
    exact h₂ u.symm
  · calc
      _ = 2*(f 0 0+1)-2 := by ring
      _ = 2*(B*f 0 4)-(1+A+B)*f 0 4 := by rw [v.base,u]
      _ = _ := by ring

end Rim

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
