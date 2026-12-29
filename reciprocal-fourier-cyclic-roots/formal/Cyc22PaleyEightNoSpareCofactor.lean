module

public import Cyc22PaleyEightNoSpareSurplus

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

/-- Unit-frequency evaluation of the orbit for three column residues. -/
abbrev minor (q : C22ProjectiveRoot) (y : CentralFold.TripleJets.Labels) (a b c : F) :=
  priceAt q 1 (orbit y a b c)

/-- Three wave entries of a column at the specified frequency. -/
abbrev col :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.TripleJets.wave

theorem minor_read (q : C22ProjectiveRoot) (y : CentralFold.TripleJets.Labels) (a b c : F) :
    minor q y a b c = br (col q y a) (col q y b) (col q y c) := by
  rw [minor,priceAt,orbit_at]
  simp only [one_mul,dotAt,capWave_add,br,col]
  ring

theorem minor_cycle (q : C22ProjectiveRoot) (y : CentralFold.TripleJets.Labels) (a b c : F) :
    minor q y b c a = minor q y a b c := by
  rw [minor_read,minor_read,br_rotate]

/-- An adjugate identity. No invertible-minor hypothesis occurs. -/
theorem cramer {A B C Z : Vec ℂ} {s t u v : ℂ}
    (h : ∀ i, v*Z i + (s*A i + (t*B i + u*C i)) = 0) :
    br A B C * s = v * (-br Z B C) := by
  unfold br
  linear_combination (B 1*C 2-B 2*C 1)*h 0 - (B 0*C 2-B 2*C 0)*h 1 +
    (B 0*C 1-B 1*C 0)*h 2

variable {q : C22ProjectiveRoot} {y : CentralFold.TripleJets.Labels} {a b c x : F} {Q : Signal}

/-- Four-column linear relation with coefficients supplied by the signal. -/
abbrev Depend (q : C22ProjectiveRoot)
    (y : CentralFold.TripleJets.Labels) (Q : Signal) (x a b c : F) :=
  ∀ i, Q x*col q y x i +
    (Q a*col q y a i + (Q b*col q y b i + Q c*col q y c i)) = 0

theorem Depend.cycle (h : Depend q y Q x a b c) : Depend q y Q x b c a := by
  intro i
  linear_combination h i

theorem Depend.pay (h : Depend q y Q x a b c) :
    Cost q (Q x) (minor q y a b c * Q a) := by
  refine ⟨-orbit y x b c,by rw [map_neg,orbit_mass,neg_zero],?_⟩
  rw [map_neg,minor_read]
  change _ = Q x * (-minor q y x b c)
  rw [minor_read]
  exact cramer h

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
