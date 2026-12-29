module

public import Cyc22PaleySixFieldValues
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

theorem triple {q : C22ProjectiveRoot} {A : Signal} {k l : F} (hl : l ≠ 0)
    (h v : F) (a b c : ℕ) (hab : (a : F) ≠ b) (hac : (a : F) ≠ c) (hbc : (b : F) ≠ c)
    (ha : Within {k+(a:F)*l,k+(b:F)*l,k+(c:F)*l} A) :
    probe q A h k v =
      fiveAmp q A h (k+(a:F)*l) * capWave q ((v-h)*l)^a +
      fiveAmp q A h (k+(b:F)*l) * capWave q ((v-h)*l)^b +
      fiveAmp q A h (k+(c:F)*l) * capWave q ((v-h)*l)^c := by
  have hi := affine_inj k hl
  have hx : k+(a:F)*l ∉ ({k+(b:F)*l,k+(c:F)*l} : Keys) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨fun e => hab (hi e),fun e => hac (hi e)⟩
  have hy : k+(b:F)*l ∉ ({k+(c:F)*l} : Keys) :=
    fun e => hbc (hi (Finset.mem_singleton.mp e))
  rw [five_probe_sum q ha,Finset.sum_insert hx,Finset.sum_insert hy,Finset.sum_singleton]
  rw [phase_offset,phase_offset,phase_offset]
  ring

theorem triple_even {q : C22ProjectiveRoot} {A : Signal} {k l : F} (hl : l ≠ 0)
    (ha : Within (X k l) A) (h v : F) :
    probe q A h k v =
      fiveAmp q A h k + fiveAmp q A h (k+4*l) * capWave q ((v-h)*l)^4 +
        fiveAmp q A h (k+5*l) * capWave q ((v-h)*l)^5 := by
  have he : Within {k+(↑(0:ℕ):F)*l,k+(↑(4:ℕ):F)*l,k+(↑(5:ℕ):F)*l} A := by
    simpa [X] using ha
  simpa using triple (q := q) (k := k) hl h v 0 4 5 (by decide) (by decide) (by decide) he

theorem triple_odd {q : C22ProjectiveRoot} {B : Signal} {k l : F} (hl : l ≠ 0)
    (hb : Within (Y k l) B) (h v : F) :
    probe q B h k v =
      fiveAmp q B h (k+l) * capWave q ((v-h)*l) +
      fiveAmp q B h (k+2*l) * capWave q ((v-h)*l)^2 +
      fiveAmp q B h (k+6*l) * capWave q ((v-h)*l)^6 := by
  have he : Within {k+(↑(1:ℕ):F)*l,k+(↑(2:ℕ):F)*l,k+(↑(6:ℕ):F)*l} B := by
    simpa [Y] using hb
  simpa using triple (q := q) (k := k) hl h v 1 2 6 (by decide) (by decide) (by decide) he

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
