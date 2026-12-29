module

public import Cyc22PaleyBandSixUpperTieDecision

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

/-- Both cubics must pass. This is a scalar necessary test, not a
predicate characterising any set of frequency labels. -/
abbrev gates (U w : F) := U ≠ 0 ∧ (w = 0 ∨ w^2 = 4*U^3)

/-- Ninth power times the quadratic obstruction for the tied parameters. -/
abbrev kappa (u e : F) := u^9*(u^2+4*(e^2+1))

theorem fixed : ∀ i : Fin 10, ∀ e : F,
    let u := step i
    let h := kappa u e
    gates (plusLin u e) (h+tilt u e) →
    gates (minusLin u e) (h-tilt u e) →
    h+u*(u^2+e+3) = 0 := by decide

theorem kappa_of {u e h : F} (hu : u ≠ 0) (he : u*h = u^2+4*(e^2+1)) :
    h = kappa u e := by
  obtain ⟨i,rfl⟩ := step_onto _ hu
  rw [kappa,← he,← mul_assoc,(by decide : ∀ j, (step j)^9*step j = 1) i,one_mul]

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
