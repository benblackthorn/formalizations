module

public import Cyc22EraseLiveThreeRecenter

public section

/- Each of the two permutation classes is a zero-sum triple, not a
   six-key determinant with coincident keys silently removed. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
open scoped BigOperators Classical

/-- Three dot products indexed by the even permutations of a triad. -/
@[expose] def evenClass (p : Dyad) (t : Triad) (x : Axis) : Triad :=
  (x*t.1 + (p.1*t.2.1 + p.2*t.2.2),
   x*t.2.1 + (p.1*t.2.2 + p.2*t.1),
   x*t.2.2 + (p.1*t.1 + p.2*t.2.1))

/-- Three dot products indexed by the odd permutations of a triad. -/
@[expose] def oddClass (p : Dyad) (t : Triad) (x : Axis) : Triad :=
  (x*t.1 + (p.1*t.2.2 + p.2*t.2.1),
   x*t.2.1 + (p.1*t.1 + p.2*t.2.2),
   x*t.2.2 + (p.1*t.2.1 + p.2*t.1))

/-- Product of the three coordinates of a triad. -/
@[expose] def e3 (t : Triad) := t.1*t.2.1*t.2.2
/-- Sum of the indicated powers of the three triad coordinates. -/
@[expose] def powerSum (n : ℕ) (t : Triad) := t.1^n + t.2.1^n + t.2.2^n

theorem alternant (n : ℕ) (p : Dyad) (t : Triad) (x : Axis) :
    m n (Triple.keyWave p t x) =
      powerSum n (evenClass p t x) - powerSum n (oddClass p t x) := by
  simp only [Triple.keyWave,Triple.cross,plus,difference,evenClass,oddClass,powerSum]
  ring

variable {t : Triad}

theorem cubic_step (h : mass t = 0) (n : ℕ) :
    powerSum (n+3) t = e3 t * powerSum n t - e2 t * powerSum (n+1) t := by
  have roots : t.1^3 = e3 t - e2 t*t.1 ∧
      t.2.1^3 = e3 t - e2 t*t.2.1 ∧ t.2.2^3 = e3 t - e2 t*t.2.2 := by
    have e : t.2.2 = -(t.1+t.2.1) := by
      calc
        _ = mass t - (t.1+t.2.1) := by unfold mass; ring
        _ = _ := by rw [h,zero_sub]
    simp only [e2,e3,e]
    exact ⟨by ring,by ring,by ring⟩
  simp only [powerSum,pow_add,pow_one,roots.1,roots.2.1,roots.2.2]
  ring

theorem newton (h : mass t = 0) :
    powerSum 6 t = 3*(e3 t)^2 - 2*(e2 t)^3 ∧
      powerSum 7 t = 7*(e2 t)^2 * e3 t := by
  have z : powerSum 0 t = 3 := by unfold powerSum; ring
  have a : powerSum 1 t = 0 := by simpa only [powerSum,pow_one,mass] using h
  have b : powerSum 2 t = -2 * e2 t := by
    calc
      _ = mass t ^ 2 - 2*e2 t := by simp only [powerSum,mass,e2]; ring
      _ = _ := by rw [h]; ring
  have c : powerSum 3 t = 3 * e3 t := by
    rw [cubic_step h 0,z,a]; ring
  have d : powerSum 4 t = 2*(e2 t)^2 := by
    rw [cubic_step h 1,a,b]; ring
  have e : powerSum 5 t = -5 * e2 t * e3 t := by
    rw [cubic_step h 2,b,c]; ring
  constructor
  · rw [cubic_step h 3,c,d]; ring
  · rw [cubic_step h 4,d,e]; ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
end
