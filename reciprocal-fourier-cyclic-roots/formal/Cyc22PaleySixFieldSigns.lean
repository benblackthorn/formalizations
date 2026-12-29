module

public import Cyc22PaleySixFieldArcs
public import Cyc22PaleySixFieldRise
public import Cyc22PaleyFiveSpike
public import Cyc22PaleySixFieldPhase

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

variable {q : C22ProjectiveRoot} {A B : Signal} {M : Keys} {w h d : F}
  (g : ChannelsAt q M {w} (outer h d) (inner h d) A B)

include g

theorem rise_plus (n : ℕ) (hn : index n ∈ ({3,-3,5,-5} : Keys)) :
    rise q A h d w n = -fiveAmp q B h w := by
  have ht : h+index n*d ∈ outer h d := arc_mem h d hn
  rw [rise,g.five_plus w _ ht,sub_self,zero_mul,capWave_zero,mul_one]

theorem rise_minus (n : ℕ) (hn : index n ∈ ({0,1,-1} : Keys)) :
    rise q A h d w n = fiveAmp q B h w := by
  have ht : h+index n*d ∈ inner h d := arc_mem h d hn
  rw [rise,g.five_minus w _ ht,sub_self,zero_mul,capWave_zero,mul_one]

theorem odd_line (hm : M.card = 5) (hd : d ≠ 0) (r : Five)
    (ht : M.image (tones d w) = r.keys) :
    readAt (capWave q) r.rising = readAt (capWave q) r.falling := by
  have hn : fiveAmp q B h w ≠ 0 := by
    apply g.five_spike
    rw [hm,arc_total h hd]
    decide
  have he := recurrence g.left q h d w r ht
  rw [rise_plus g 0 (by decide),rise_plus g 1 (by decide),rise_minus g 2 (by decide),
    rise_minus g 3 (by decide),rise_plus g 4 (by decide),rise_plus g 5 (by decide)] at he
  simp only [Five.rising,Five.falling,read_append,Five.wave_one,Five.wave_two,
    Five.wave_three,Five.wave_four,Five.wave_five,readAt,capWave_zero]
  apply mul_left_cancel₀ hn
  linear_combination he

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
