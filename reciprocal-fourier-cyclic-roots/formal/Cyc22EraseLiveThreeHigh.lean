module

public import Cyc22EraseLiveThreeClass

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

/- Consecutive offsets at eight, nine and ten. The tenth one uses actual
   vanishing of every coefficient of the disjoint stroke. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
open scoped BigOperators Classical
open First (Packet)

theorem ninth {a b : Packet} (l : Hollow a) (r : Hollow b)
    (u : m 4 a = 0) (v : m 4 b = 0) :
    m 9 (times a b) = 84 * (m 3 a * m 6 b + m 6 a * m 3 b) := by
  have f : (fun x y : Axis => (x+y)^9) = fun x y : Axis =>
      x^0*y^9 + 9*(x^1*y^8) + 36*(x^2*y^7) + 84*(x^3*y^6) +
      126*(x^4*y^5) + 126*(x^5*y^4) + 84*(x^6*y^3) +
      36*(x^7*y^2) + 9*(x^8*y^1) + x^9*y^0 := by
    funext x y
    ring
  rw [product,f]
  simp only [terms,scalar,monomial,l.1,l.2.1,l.2.2,r.1,r.2.1,r.2.2,u,v]
  ring

theorem tenth {a b : Packet} (l : Hollow a) (r : Hollow b)
    (u : m 4 a = 0) (v : m 4 b = 0) :
    m 10 (times a b) = 120 * (m 3 a * m 7 b + m 7 a * m 3 b) +
      252 * m 5 a * m 5 b := by
  have f : (fun x y : Axis => (x+y)^10) = fun x y : Axis =>
      x^0*y^10 + 10*(x^1*y^9) + 45*(x^2*y^8) + 120*(x^3*y^7) +
      210*(x^4*y^6) + 252*(x^5*y^5) + 210*(x^6*y^4) + 120*(x^7*y^3) +
      45*(x^8*y^2) + 10*(x^9*y^1) + x^10*y^0 := by
    funext x y
    ring
  rw [product,f]
  simp only [terms,scalar,monomial,l.1,l.2.1,l.2.2,r.1,r.2.1,r.2.2,u,v]
  ring

/-- Product of the two monic dyad quadratics at the input residue. -/
@[expose] def pad (p r : Dyad) (x : Axis) := prod p x * prod r x

/-- Sum of the two quadratic triad contributions. -/
@[expose] def upperE (p r : Dyad) (t s : Triad) (x : Axis) := E p t x + E r s x
/-- Difference of the two cubic triad contributions. -/
@[expose] def upperJ (p r : Dyad) (t s : Triad) (x : Axis) := J r s x - J p t x
/-- Quartic expression in the two quadratic triad contributions. -/
@[expose] def upperD (p r : Dyad) (t s : Triad) (x : Axis) :=
  2*(upperE p r t s x)^2 + E p t x*E r s x

theorem high {t s : Triad} (ct : mass t = 0) (cs : mass s = 0)
    (p r : Dyad) (x : Axis) :
    m 8 (beamPair p r t s x) =
      840 * gain p t * gain r s * (pad p r x * upperE p r t s x) ∧
    m 9 (beamPair p r t s x) =
      756 * gain p t * gain r s * (pad p r x * upperJ p r t s x) ∧
    m 10 (beamPair p r t s x) =
      -1260 * gain p t * gain r s * (pad p r x * upperD p r t s x) := by
  obtain ⟨a,b,c,d⟩ := digits ct p x
  obtain ⟨e,f,g,h⟩ := other_digits cs r x
  have l := low p t x
  have o := low (reverse r) s (-x)
  unfold beamPair pad
  refine ⟨?_,?_,?_⟩
  · rw [eighth l o,cubic p t,negative3,a,b,e,f]
    unfold upperE
    ring
  · rw [ninth l o a e,cubic p t,negative3,c,g]
    unfold upperJ
    ring
  · rw [tenth l o a e,cubic p t,negative3,b,d,f,h]
    unfold upperD upperE
    ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
end
