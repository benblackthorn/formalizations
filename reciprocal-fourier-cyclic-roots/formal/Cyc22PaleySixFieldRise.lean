module

import Cyc22SevenActual
public import Cyc22PaleySixFieldValues
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
  renaming wave_nat → pulse_pow

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- Arithmetic progression of sample indices beginning at negative five with step two. -/
@[expose] def index (n : ℕ) : F := -5+2*(n : F)

/-- Probe evaluation at the indexed point in the progression. -/
@[expose] def rise (q : C22ProjectiveRoot) (A : Signal) (h d w : F) (n : ℕ) : ℂ :=
  probe q A h w (h+index n*d)

/-- The step along the six odd samples is two, not one. -/
@[expose] def tones (d w i : F) : F := 2*d*(i-w)

/-- Five-site amplitude multiplied by the phase at the initial offset. -/
@[expose] def initial (q : C22ProjectiveRoot) (A : Signal) (h d w i : F) : ℂ :=
  fiveAmp q A h i * capWave q (-5*d*(i-w))

theorem rise_terms {M : Keys} {A : Signal} (ha : Within M A)
    (q : C22ProjectiveRoot) (h d w : F) (n : ℕ) :
    rise q A h d w n =
      ∑ i ∈ M, initial q A h d w i * capWave q (tones d w i)^n := by
  rw [rise,five_probe_sum q ha]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [initial,← pulse_pow,mul_assoc,← capWave_add]
  rw [show (h+index n*d-h)*(i-w) = -5*d*(i-w)+tones d w i*(n:F) by
    unfold index tones
    ring]

theorem recurrence {M : Keys} {A : Signal} (ha : Within M A)
    (q : C22ProjectiveRoot) (h d w : F) (r : Five) (ht : M.image (tones d w) = r.keys) :
    rise q A h d w 5 - r.sym1 (capWave q)*rise q A h d w 4 +
    r.sym2 (capWave q)*rise q A h d w 3 - r.sym3 (capWave q)*rise q A h d w 2 +
    r.sym4 (capWave q)*rise q A h d w 1 - r.sym5 (capWave q)*rise q A h d w 0 = 0 := by
  simp only [rise_terms ha,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hm : tones d w i ∈ r.keys := ht ▸ Finset.mem_image_of_mem (tones d w) hi
  have hz := r.vanishes (capWave q) hm
  rw [Five.via] at hz
  linear_combination initial q A h d w i * hz

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
