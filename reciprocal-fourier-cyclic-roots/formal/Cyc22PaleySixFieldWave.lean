module

public import Cyc22PaleySixFieldAtom

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

variable (q : C22ProjectiveRoot) (k l z d r : F)

theorem even_wave :
    ft q (evenWord q k l z d) (z+r*d) =
      capWave q (r*d*k)*evenScore (rotor q (l*d)) r := by
  simp only [evenWord,ft_sub,Pi.sub_apply,atom_wave,evenScore,evenPos,evenNeg,
    readAt,mul_zero,add_zero]
  ring

theorem odd_wave :
    ft q (oddWord q k l z d) (z+r*d) =
      capWave q (r*d*k)*oddScore (rotor q (l*d)) r := by
  simp only [oddWord,ft_add,ft_sub,Pi.add_apply,Pi.sub_apply,atom_wave,oddScore,
    oddPos,oddNeg,readAt]
  ring

theorem even_within : Within (X k l) (evenWord q k l z d) := by
  intro x hx
  by_contra hn
  simp only [X,Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  exact hx (by simp [evenWord,atom,fourPulse,SevenOne.point,hn.1,hn.2.1,hn.2.2])

theorem odd_within : Within (Y k l) (oddWord q k l z d) := by
  intro x hx
  by_contra hn
  simp only [Y,Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  exact hx (by simp [oddWord,atom,fourPulse,SevenOne.point,hn.1,hn.2.1,hn.2.2])

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
