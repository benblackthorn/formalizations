module

public import Cyc22EraseLiveThreeMoment

public section

/- The first surviving signed alternant is third order in each triple. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
open scoped BigOperators Classical
open First (Packet)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Vanishing of the zeroth, first and second packet moments. -/
@[expose] def Hollow (a : Packet) : Prop := m 0 a = 0 ∧ m 1 a = 0 ∧ m 2 a = 0

theorem sixth {a b : Packet} (l : Hollow a) (r : Hollow b) :
    m 6 (times a b) = 20 * m 3 a * m 3 b := by
  have f : (fun x y : Axis => (x+y)^6) = fun x y : Axis =>
      x^0*y^6 + 6*(x^1*y^5) + 15*(x^2*y^4) + 20*(x^3*y^3) +
      15*(x^4*y^2) + 6*(x^5*y^1) + x^6*y^0 := by
    funext x y
    ring
  rw [product,f]
  simp only [terms,scalar,monomial,l.1,l.2.1,l.2.2,r.1,r.2.1,r.2.2]
  ring

theorem seventh {a b : Packet} (l : Hollow a) (r : Hollow b) :
    m 7 (times a b) = 35 * (m 3 a * m 4 b + m 4 a * m 3 b) := by
  have f : (fun x y : Axis => (x+y)^7) = fun x y : Axis =>
      x^0*y^7 + 7*(x^1*y^6) + 21*(x^2*y^5) + 35*(x^3*y^4) +
      35*(x^4*y^3) + 21*(x^5*y^2) + 7*(x^6*y^1) + x^7*y^0 := by
    funext x y
    ring
  rw [product,f]
  simp only [terms,scalar,monomial,l.1,l.2.1,l.2.2,r.1,r.2.1,r.2.2]
  ring

/-- Vandermonde product of the three triad differences. -/
@[expose] def delta (t : Triad) : Axis :=
  (t.2.1 - t.1) * (t.2.2 - t.1) * (t.2.2 - t.2.1)
/-- Sum of the three coordinates of a triad. -/
@[expose] def mass (t : Triad) : Axis := t.1+t.2.1+t.2.2
/-- Product of the two differences from a dyad. -/
@[expose] def prod (p : Dyad) (x : Axis) : Axis := (x-p.1)*(x-p.2)
/-- Dyad difference multiplied by the triad Vandermonde factor. -/
@[expose] def gain (p : Dyad) (t : Triad) : Axis := (p.2-p.1)*delta t

theorem delta_ne {t : Triad} (st : Separate t) : delta t ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm st.1))
    (sub_ne_zero.mpr (Ne.symm st.2.1))) (sub_ne_zero.mpr (Ne.symm st.2.2))

theorem gain_ne {p : Dyad} {t : Triad} (np : p.1 ≠ p.2) (st : Separate t) :
    gain p t ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr (Ne.symm np)) (delta_ne st)

theorem low (p : Dyad) (t : Triad) (x : Axis) : Hollow (Triple.keyWave p t x) := by
  unfold Hollow
  simp only [Triple.keyWave,Triple.cross,plus,difference]
  exact ⟨by ring,by ring,by ring⟩

theorem cubic (p : Dyad) (t : Triad) (x : Axis) :
    m 3 (Triple.keyWave p t x) = 3 * gain p t * prod p x := by
  simp only [Triple.keyWave,Triple.cross,plus,difference,gain,prod,delta]
  ring

theorem fourth (p : Dyad) (t : Triad) (x : Axis) :
    m 4 (Triple.keyWave p t x) =
      4 * gain p t * prod p x * (x+p.1+p.2) * mass t := by
  simp only [Triple.keyWave,Triple.cross,plus,difference,gain,prod,delta,mass]
  ring

theorem negative3 (r : Dyad) (s : Triad) (x : Axis) :
    m 3 (Triple.keyWave (reverse r) s (-x)) = -(3 * gain r s * prod r x) := by
  rw [cubic]
  simp only [reverse,gain,prod]
  ring

theorem negative4 (r : Dyad) (s : Triad) (x : Axis) :
    m 4 (Triple.keyWave (reverse r) s (-x)) =
      4 * gain r s * prod r x * (x+r.1+r.2) * mass s := by
  rw [fourth]
  simp only [reverse,gain,prod]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
end
