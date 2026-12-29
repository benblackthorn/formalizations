module

public import Cyc22EraseLiveThreeCubic

public section

/- E is the common second symmetric function of the two permutation
   classes. J is the SUM of their third symmetric functions. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
open scoped BigOperators Classical

/-- Quadratic factor in a residue and a dyad times the second triad invariant. -/
@[expose] def E (p : Dyad) (t : Triad) (x : Axis) :=
  (x^2 - (p.1+p.2)*x + p.1^2 + p.2^2 - p.1*p.2) * e2 t

/-- Cubic factor in a residue and a dyad times the third triad invariant. -/
@[expose] def J (p : Dyad) (t : Triad) (x : Axis) :=
  (2*x-p.1-p.2)*(2*p.1-x-p.2)*(2*p.2-x-p.1)*e3 t

variable {t : Triad}

theorem pair_classes (h : mass t = 0) (p : Dyad) (x : Axis) :
    mass (evenClass p t x) = 0 ∧ mass (oddClass p t x) = 0 ∧
    e2 (evenClass p t x) = E p t x ∧ e2 (oddClass p t x) = E p t x ∧
    e3 (evenClass p t x) + e3 (oddClass p t x) = J p t x := by
  have e : t.2.2 = -(t.1+t.2.1) := by
    calc
      _ = mass t - (t.1+t.2.1) := by unfold mass; ring
      _ = _ := by rw [h,zero_sub]
  simp only [mass,evenClass,oddClass,E,J,e2,e3,e]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

theorem class_difference (p : Dyad) (t : Triad) (x : Axis) :
    e3 (evenClass p t x) - e3 (oddClass p t x) = gain p t * prod p x := by
  simp only [e3,evenClass,oddClass,gain,prod,delta]
  ring

theorem digits (h : mass t = 0) (p : Dyad) (x : Axis) :
    m 4 (Triple.keyWave p t x) = 0 ∧
    m 5 (Triple.keyWave p t x) = -5 * E p t x * (gain p t * prod p x) ∧
    m 6 (Triple.keyWave p t x) = 3 * J p t x * (gain p t * prod p x) ∧
    m 7 (Triple.keyWave p t x) = 7 * (E p t x)^2 * (gain p t * prod p x) := by
  obtain ⟨a,b,c,d,e⟩ := pair_classes h p x
  obtain ⟨a₆,a₇⟩ := newton a
  obtain ⟨b₆,b₇⟩ := newton b
  refine ⟨?_,?_,?_,?_⟩
  · rw [fourth,h,mul_zero]
  · have l : low5 p t x = -E p t x := by
      simp only [low5,h2,h,E]
      simp only [mass,e2]
      ring
    rw [fifth,l]; ring
  · rw [alternant,a₆,b₆,c,d,← e,← class_difference]
    ring
  · rw [alternant,a₇,b₇,c,d,← class_difference]
    ring

theorem other_digits (h : mass t = 0) (p : Dyad) (x : Axis) :
    m 4 (Triple.keyWave (reverse p) t (-x)) = 0 ∧
    m 5 (Triple.keyWave (reverse p) t (-x)) = 5 * E p t x * (gain p t * prod p x) ∧
    m 6 (Triple.keyWave (reverse p) t (-x)) = 3 * J p t x * (gain p t * prod p x) ∧
    m 7 (Triple.keyWave (reverse p) t (-x)) = -7 * (E p t x)^2 * (gain p t * prod p x) := by
  obtain ⟨a,b,c,d⟩ := digits h (reverse p) (-x)
  have l : E (reverse p) t (-x) = E p t x := by simp only [E,reverse]; ring
  have u : J (reverse p) t (-x) = -J p t x := by simp only [J,reverse]; ring
  have g : gain (reverse p) t = -gain p t := by simp only [gain,reverse]; ring
  have v : prod (reverse p) (-x) = prod p x := by simp only [prod,reverse]; ring
  refine ⟨a,?_,?_,?_⟩
  · rw [b,l,g,v]; ring
  · rw [c,u,g,v]; ring
  · rw [d,l,g,v]; ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
end
