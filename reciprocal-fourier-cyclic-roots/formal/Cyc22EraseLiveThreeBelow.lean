module

public import Cyc22EraseLiveThreeSlide

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
open scoped BigOperators Classical
open First (Packet)

/-- Vanishing of packet moments in degrees zero through five. -/
structure Below (a : Packet) : Prop where
  m0 : m 0 a = 0
  m1 : m 1 a = 0
  m2 : m 2 a = 0
  m3 : m 3 a = 0
  m4 : m 4 a = 0
  m5 : m 5 a = 0

theorem below {a b : Packet} (l : Hollow a) (r : Hollow b) :
    Below (times a b) := by
  constructor
  · have f : (fun x y : Axis => (x+y)^0) = fun x y : Axis => x^0*y^0 := by
      funext x y; ring
    rw [product,f,monomial,l.1,zero_mul]
  · have f : (fun x y : Axis => (x+y)^1) = fun x y : Axis =>
        x^0*y^1 + x^1*y^0 := by funext x y; ring
    rw [product,f]
    simp only [terms,monomial,l.1,l.2.1,zero_mul,zero_add]
  · have f : (fun x y : Axis => (x+y)^2) = fun x y : Axis =>
        x^0*y^2 + 2*(x^1*y^1) + x^2*y^0 := by funext x y; ring
    rw [product,f]
    simp only [terms,scalar,monomial,l.1,l.2.1,l.2.2,zero_mul,mul_zero,zero_add]
  · have f : (fun x y : Axis => (x+y)^3) = fun x y : Axis =>
        x^0*y^3 + 3*(x^1*y^2) + 3*(x^2*y^1) + x^3*y^0 := by funext x y; ring
    rw [product,f]
    simp only [terms,scalar,monomial,l.1,l.2.1,l.2.2,r.1,zero_mul,mul_zero,zero_add]
  · have f : (fun x y : Axis => (x+y)^4) = fun x y : Axis =>
        x^0*y^4 + 4*(x^1*y^3) + 6*(x^2*y^2) + 4*(x^3*y^1) + x^4*y^0 := by
      funext x y; ring
    rw [product,f]
    simp only [terms,scalar,monomial,l.1,l.2.1,l.2.2,r.1,r.2.1,zero_mul,mul_zero,zero_add]
  · have f : (fun x y : Axis => (x+y)^5) = fun x y : Axis =>
        x^0*y^5 + 5*(x^1*y^4) + 10*(x^2*y^3) + 10*(x^3*y^2) + 5*(x^4*y^1) +
        x^5*y^0 := by funext x y; ring
    rw [product,f]
    simp only [terms,scalar,monomial,l.1,l.2.1,l.2.2,r.1,r.2.1,r.2.2,
      zero_mul,mul_zero,zero_add]

theorem initial {t s : Triad} (ct : mass t = 0) (cs : mass s = 0)
    (p r : Dyad) (x : Axis) :
    m 6 (beamPair p r t s x) = -180 * gain p t * gain r s * pad p r x ∧
    m 7 (beamPair p r t s x) = 0 := by
  unfold beamPair pad
  constructor
  · rw [sixth (low _ _ _) (low _ _ _),cubic p t,negative3]
    ring
  · rw [seventh (low _ _ _) (low _ _ _),fourth p t,negative4,ct,cs]
    ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
end
