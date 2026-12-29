module

public import Cyc22EraseLiveThreeOverlap

public section

/- The eighth moment uses the actual signed cubic/fourth/fifth offsets. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
open scoped BigOperators Classical
open First (Packet flat)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem eighth {a b : Packet} (l : Hollow a) (r : Hollow b) :
    m 8 (times a b) = 56 * m 3 a * m 5 b +
      70 * m 4 a * m 4 b + 56 * m 5 a * m 3 b := by
  have f : (fun x y : Axis => (x+y)^8) = fun x y : Axis =>
      x^0*y^8 + 8*(x^1*y^7) + 28*(x^2*y^6) + 56*(x^3*y^5) + 70*(x^4*y^4) +
      56*(x^5*y^3) + 28*(x^6*y^2) + 8*(x^7*y^1) + x^8*y^0 := by
    funext x y
    ring
  rw [product,f]
  simp only [terms,scalar,monomial,l.1,l.2.1,l.2.2,r.1,r.2.1,r.2.2]
  ring

/-- Second elementary symmetric polynomial of the three coordinates. -/
@[expose] def e2 (t : Triad) := t.1*t.2.1 + t.1*t.2.2 + t.2.1*t.2.2
/-- Complete homogeneous quadratic polynomial in a triad. -/
@[expose] def h2 (t : Triad) := mass t ^ 2 - e2 t

/-- Fifth moment expression from the quadratic symmetric functions of two triads. -/
@[expose] def low5 (p : Dyad) (t : Triad) (x : Axis) :=
  h2 (x,p.1,p.2) * h2 t + 2 * e2 (x,p.1,p.2) * e2 t

theorem fifth (p : Dyad) (t : Triad) (x : Axis) :
    m 5 (Triple.keyWave p t x) = 5 * gain p t * prod p x * low5 p t x := by
  simp only [Triple.keyWave,Triple.cross,plus,difference,gain,prod,delta,low5,h2,e2,mass]
  ring

theorem negative5 (r : Dyad) (s : Triad) (x : Axis) :
    m 5 (Triple.keyWave (reverse r) s (-x)) = -(5 * gain r s * prod r x * low5 r s x) := by
  rw [fifth]
  have z : low5 (reverse r) s (-x) = low5 r s x := by
    simp only [low5,h2,e2,mass,reverse]
    ring
  rw [z]
  simp only [reverse,gain,prod]
  ring

/-- Combination of two fifth-moment terms with the mixed mass contribution. -/
@[expose] def bracket (p r : Dyad) (t s : Triad) (x : Axis) : Axis :=
  -3 * (low5 p t x + low5 r s x) +
    4 * (x+p.1+p.2)*(x+r.1+r.2)*mass t*mass s

theorem leading (p r : Dyad) (t s : Triad) (x : Axis) :
    m 8 (times (Triple.keyWave p t x) (Triple.keyWave (reverse r) s (-x))) =
      280 * gain p t * gain r s * (prod p x * prod r x * bracket p r t s x) := by
  rw [eighth (low _ _ _) (low _ _ _),cubic p t,fourth p t,fifth p t,
    negative3,negative4,negative5]
  unfold bracket
  ring

variable {p r : Dyad} {t s : Triad} {M : Finset Axis}

theorem offset (h : flat (stroke p r t s M))
    (np : p.1 ≠ p.2) (nr : r.1 ≠ r.2) (st : Separate t) (ss : Separate s) :
    (∑ x ∈ M, prod p x * prod r x * bracket p r t s x) = 0 := by
  have z := vanishes h 8 (by decide)
  have a : (280:Axis)*gain p t*gain r s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (gain_ne np st)) (gain_ne nr ss)
  apply mul_left_cancel₀ a
  rw [mul_zero,← z,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact (leading p r t s x).symm

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
end
