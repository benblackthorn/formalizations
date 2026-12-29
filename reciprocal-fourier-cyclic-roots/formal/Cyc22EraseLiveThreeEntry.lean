module

public import Cyc22EraseLiveThreeDischarge
public import Cyc22EraseLiveThreeContest

public section

/- Two arbitrary row triples. There is no common-centre assumption
   in this formula. The signs are contained in the second triple. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
open scoped BigOperators Classical
open Moment Lifts
open First (Packet shift)

/-- Product of the two triad Vandermonde factors. -/
@[expose] def scale0 (t s : Triad) := Moment.delta t * Moment.delta s
/-- Quadratic mass equal to the sum of squares minus the sum of pair products. -/
@[expose] def mass2 (l : Triad) := l.1^2 - (l.2.1+l.2.2)*l.1 +
  l.2.1^2 + l.2.2^2 - l.2.1*l.2.2
/-- Product of the three centered linear factors in the cubic mass. -/
@[expose] def mass3 (l : Triad) := (2*l.1-l.2.1-l.2.2)*(2*l.2.1-l.1-l.2.2)*(2*l.2.2-l.1-l.2.1)
/-- Mass-weighted sum of the means of two triads. -/
@[expose] def d1 (l r t s : Triad) := mass l * mean t + mass r * mean s
/-- Quadratic masses paired with the centered second elementary symmetric functions. -/
@[expose] def d2 (l r t s : Triad) := mass2 l * e2 (core t) + mass2 r * e2 (core s)
/-- Cubic masses paired with the centered third elementary symmetric functions. -/
@[expose] def d3 (l r t s : Triad) := mass3 l * e3 (core t) + mass3 r * e3 (core s)
/-- Quartic expression in the two weighted quadratic terms. -/
@[expose] def d4 (l r t s : Triad) := 2 * d2 l r t s ^ 2 +
  (mass2 l * e2 (core t))*(mass2 r * e2 (core s))

/-- Probe for the eighth moment from the first two mixed expressions. -/
@[expose] def probe8 (l r t s : Triad) := d2 l r t s - 6*d1 l r t s^2
/-- Probe for the ninth moment from the first three mixed expressions. -/
@[expose] def probe9 (l r t s : Triad) := d3 l r t s - 10*d1 l r t s*d2 l r t s + 20*d1 l r t s^3
/-- Probe for the tenth moment including the quartic correction. -/
@[expose] def probe10 (l r t s : Triad) := d4 l r t s + 6*d1 l r t s*d3 l r t s -
  30*d1 l r t s^2*d2 l r t s + 30*d1 l r t s^4

theorem gain_prod (l t : Triad) :
    gain l.2 t * Moment.prod l.2 l.1 = Moment.delta l * Moment.delta t := by
  simp only [gain,Moment.prod,Moment.delta]
  ring

theorem det_core (t : Triad) : Moment.delta (core t) = Moment.delta t := by
  simp only [Moment.delta,core,center]
  ring

theorem reduce (l r t s : Triad) :
    blade l r t s = shift (d1 l r t s) (blade l r (core t) (core s)) := by
  funext k
  change blade l r t s k = blade l r (core t) (core s) (k-d1 l r t s)
  unfold blade core
  rw [translate,translate,offset_times]
  rw [show k-d1 l r t s -
      (-(l.1+l.2.1+l.2.2)*mean t + -(r.1+r.2.1+r.2.2)*mean s) = k by
        simp only [d1,mass]; ring]

theorem third (l t : Triad) :
    m 3 (Triple.keyWave l.2 t l.1) = 3 * (Moment.delta l * Moment.delta t) := by
  rw [cubic,← gain_prod]
  ring

theorem initial (l r t s : Triad) :
    m 6 (blade l r t s) = 180 * scale0 t s * scale0 l r ∧
    m 7 (blade l r t s) = 420 * scale0 t s *
      (scale0 l r * (mass l*mass t + mass r*mass s)) := by
  unfold blade scale0
  constructor
  · rw [sixth (low _ _ _) (low _ _ _),third l t,third r s]
    ring
  rw [seventh (low _ _ _) (low _ _ _),third l t,third r s,
    fourth l.2 t,fourth r.2 s,mul_assoc 4 (gain l.2 t),mul_assoc 4 (gain r.2 s),
    gain_prod l t,gain_prod r s]
  simp only [mass]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
end
