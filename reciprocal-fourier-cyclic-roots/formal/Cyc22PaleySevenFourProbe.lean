module

import Cyc22PaleySixFieldTriple
public import Cyc22PaleySevenFourRebase
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

theorem probe_strip {q : C22ProjectiveRoot} {A : Signal} {k l : F} (hl : l ≠ 0)
    (ha : Within (strip k l) A) (h v : F) :
    probe q A h k v =
      fiveAmp q A h (k+0*l) +
      fiveAmp q A h (k+1*l) * capWave q ((v-h)*l) +
      fiveAmp q A h (k+4*l) * capWave q ((v-h)*l)^4 +
      fiveAmp q A h (k+5*l) * capWave q ((v-h)*l)^5 := by
  have hi := affine_inj k hl
  have hp (a b : ℕ) (hn : (a:F) ≠ b) : k+(a:F)*l ≠ k+(b:F)*l :=
    fun e => hn (hi e)
  have hx : k+(↑(0:ℕ):F)*l ∉
      ({k+(↑(1:ℕ):F)*l,k+(↑(4:ℕ):F)*l,k+(↑(5:ℕ):F)*l} : Keys) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨hp 0 1 (by decide),hp 0 4 (by decide),hp 0 5 (by decide)⟩
  have hy : k+(↑(1:ℕ):F)*l ∉ ({k+(↑(4:ℕ):F)*l,k+(↑(5:ℕ):F)*l} : Keys) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨hp 1 4 (by decide),hp 1 5 (by decide)⟩
  have hz : k+(↑(4:ℕ):F)*l ∉ ({k+(↑(5:ℕ):F)*l} : Keys) :=
    fun e => hp 4 5 (by decide) (Finset.mem_singleton.mp e)
  rw [five_probe_sum q ha,strip,Finset.sum_insert hx,Finset.sum_insert hy,
    Finset.sum_insert hz,Finset.sum_singleton]
  rw [phase_offset,phase_offset,phase_offset,phase_offset]
  simp; ring

theorem probe_gaps {q : C22ProjectiveRoot} {B : Signal} {k l : F} (hl : l ≠ 0)
    (hb : Within (gaps k l) B) (h v : F) :
    probe q B h k v =
      fiveAmp q B h (k+2*l) * capWave q ((v-h)*l)^2 +
      fiveAmp q B h (k+3*l) * capWave q ((v-h)*l)^3 +
      fiveAmp q B h (k+8*l) * capWave q ((v-h)*l)^8 := by
  simpa using SixField.triple (q := q) (k := k) hl h v 2 3 8 (by decide) (by decide) (by decide) hb

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
