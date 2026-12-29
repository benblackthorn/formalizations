module

public import Cyc22SixSingleProject
public import Cyc22SixSingleLine

/-! Read successive periods from the actual minority columns and force one extra equation. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

/-- A direction outside both original row layers. Both moment values here
come from D; the unknown row coefficients and the two holes are not inputs. -/
@[expose] def Direction (q : C22ProjectiveRoot) (M D : Finset F)
    (y k l : F) (e : Bool) (p r : ℂ) (t : F) : Prop :=
  Missing M y k t ∧
  moment q D t = periodLine e p (capWave q (l*t)) ∧
  moment q D (k+t) = periodLine e r (capWave q (l*(k+t)))

/-- Two equal adjacent periods and a third unequal one. -/
@[expose] def Spectrum (q : C22ProjectiveRoot) (M D : Finset F)
    (y k l : F) (e : Bool) : Prop :=
  ∃ (p r s : ℂ) (u v w : F), r ≠ s ∧ capWave q (l*u) ≠ capWave q (l*v) ∧
    Direction q M D y k l e p r u ∧ Direction q M D y k l e p r v ∧
    Direction q M D y k l e p s w

/-- Choice between zero and the supplied hole displacement. -/
@[expose] def hole (e : Bool) (l : F) : F := if e then l else 0

variable {q : C22ProjectiveRoot} {M D : Finset F} {y k l t : F}
  {e : Bool} {C : F → ℂ} {b p r : ℂ}

private theorem read_point (hl : l ≠ 0) (ho : OldEquations q M D y k l C b)
    (hd : Direction q M D y k l e p r t) :
    residueError q M D y k C b 0 + residueError q M D y k C b l * capWave q (l*t) =
      periodLine e p (capWave q (l*t)) +
        2*b * periodLine e r (capWave q (l*k) * capWave q (l*t)) := by
  rw [projected_line q hl ho hd.1, hd.2.1, hd.2.2, mul_add, capWave_add]

theorem forced_residual (hl : l ≠ 0) (ho : OldEquations q M D y k l C b)
    (hs : Spectrum q M D y k l e) :
    b = 0 ∧ residueError q M D y k C b (hole e l) = -1 := by
  obtain ⟨p', r', s', u, v, w, hrs, huv, hu, hv, hw⟩ := hs
  have h := three_points e huv hrs (capWave_ne q (l*k)) (capWave_ne q (l*w))
    (read_point hl ho hu) (read_point hl ho hv) (read_point hl ho hw)
  refine ⟨h.1, ?_⟩
  cases e <;> exact h.2

/-- The only extra evaluation is at the hole selected by the period branch. -/
theorem force_signal (hl : l ≠ 0) (ho : OldEquations q M D y k l C b)
    (hs : Spectrum q M D y k l e) (hd : hole e l ∉ D) :
    (∀ w, w ≠ 0 → w ≠ l → signal q M y C w = digit D w) ∧
      signal q M y C (hole e l) = 1 := by
  obtain ⟨hb, he⟩ := forced_residual hl ho hs
  constructor
  · intro w h₀ h₁
    have hw := ho w h₀ h₁
    simp only [residueError, hb, zero_mul, sub_zero] at hw
    exact (sub_eq_zero.mp hw).symm
  · simpa [residueError, hb, digit, hd] using he

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
