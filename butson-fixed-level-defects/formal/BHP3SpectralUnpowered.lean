module

public import BHP3SpectralFourier
public import BHP3SpectralPowers

import Mathlib.Algebra.BigOperators.Fin

public section

/- Literal, unpowered characteristic polynomial. Multiplicities here
are exponents in a product; no root separation is assumed or derived. -/
namespace BHP3Rect.Spectrum
open Polynomial

variable {K : Type*} [CommRing K]

/-- Product over the four nonzero power substitutions at a fifth root. -/
@[expose] noncomputable def orbit (z : K) (f : K → K[X]) : K[X] :=
  f z * f (z^2) * f (z^3) * f (z^4)

/-- Monic factor for the spare eigenvalue at the cube of the phase. -/
@[expose] noncomputable def linearFactor (t : K) : K[X] := X - C (t^3)

theorem reorder (χ : Phase K) (f : K → K[X]) :
    (∏ k : Fin 4, f (phaseAt χ k)) = orbit (χ.val 1) f := by
  have h₂ : χ.val 2 = (χ.val 1)^2 := by simpa only [one_mul] using Gauss.val_two χ 1
  have h₃ : χ.val 3 = (χ.val 1)^3 := by simpa only [one_mul] using Gauss.val_three χ 1
  have h₄ : χ.val 4 = (χ.val 1)^4 := by simpa only [one_mul] using Gauss.val_four χ 1
  rw [Fin.prod_univ_four]
  have h : (2 : F)^(0 : Fin 4).val = 1 ∧ (2 : F)^(1 : Fin 4).val = 2 ∧
      (2 : F)^(2 : Fin 4).val = 4 ∧ (2 : F)^(3 : Fin 4).val = 3 := by decide
  unfold phaseAt orbit
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2, h₂, h₃, h₄]
  ring1

private theorem collect (a b : K) (G L S : Fin 4 → K) :
    a^3*b * (∏ k, (a*G k)^4 * (L k*S k)^2) =
      a^19*b * (∏ k, L k)^2 * (∏ k, G k)^4 * (∏ k, S k)^2 := by
  simp only [Fin.prod_univ_four]
  ring1

theorem unpowered [IsDomain K] {χ : Phase K} {d : K}
    (hn : χ.val 1 ≠ 1) (hd : 10*d = 1) :
    (literal χ d 1).charpoly =
      (X-1)^19 * (X+1) * (orbit (χ.val 1) linearFactor)^2 *
        (orbit (χ.val 1) (g (5*d)))^4 * (orbit (χ.val 1) (s (5*d)))^2 := by
  have hm := multiplicity (fun ν => (block χ d 1 ν).charpoly)
    (fun k => (X-1) * g (5*d) (phaseAt χ k))
    (fun k => linearFactor (phaseAt χ k) * s (5*d) (phaseAt χ k))
    (generic_at hn hd) (special_at hn hd)
  rw [fourier hn hd, hm, trivial_factor hn hd]
  rw [collect ((X : K[X])-1) (X+1)
    (fun k => g (5*d) (phaseAt χ k)) (fun k => linearFactor (phaseAt χ k))
    (fun k => s (5*d) (phaseAt χ k))]
  rw [reorder χ linearFactor, reorder χ (g (5*d)), reorder χ (s (5*d))]

end BHP3Rect.Spectrum
