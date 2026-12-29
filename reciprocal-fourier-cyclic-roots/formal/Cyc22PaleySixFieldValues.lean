module

import Cyc22SevenActual
public import Cyc22PaleySixFieldAffine
public import Cyc22PaleySixFieldLacuna
public import Cyc22PaleyFiveProbe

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

/-- Coefficients at the actual smaller-parity site h. -/
@[expose] def coefficients (q : C22ProjectiveRoot) (A B : Signal) (k l h : F) : Lacuna :=
  ⟨fiveAmp q A h k, fiveAmp q B h (k+l), fiveAmp q B h (k+2*l),
    fiveAmp q A h (k+4*l), fiveAmp q A h (k+5*l), fiveAmp q B h (k+6*l)⟩

private theorem vanish_three {q : C22ProjectiveRoot} {A : Signal} {x y z : F}
    (ha : Within {x,y,z} A) (h : F)
    (hx : fiveAmp q A h x = 0) (hy : fiveAmp q A h y = 0) (hz : fiveAmp q A h z = 0) :
    A = 0 := by
  funext i
  change A i = 0
  by_contra hn
  have hm := ha i hn
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  have he : fiveAmp q A h i ≠ 0 := mul_ne_zero hn (capWave_ne q _)
  rcases hm with rfl|rfl|rfl
  · exact he hx
  · exact he hy
  · exact he hz

theorem coefficients_live {q : C22ProjectiveRoot} {A B : Signal} {k l : F} {C D : Keys}
    (g : ChannelsAt q (X k l) (Y k l) C D A B) (h : F) :
    (coefficients q A B k l h).live := by
  rintro ⟨ha,hb,hc,hd,he,hf⟩
  exact g.nontrivial ⟨vanish_three g.left h ha hd he,vanish_three g.right h hb hc hf⟩

theorem phase_offset (q : C22ProjectiveRoot) (v h k l : F) (j : ℕ) :
    capWave q ((v-h)*(k+(j : F)*l-k)) = capWave q ((v-h)*l)^j := by
  rw [← pulse_pow,show (v-h)*(k+(j : F)*l-k) = (v-h)*l*(j : F) by ring]

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
