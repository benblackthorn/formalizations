module

public import Cyc22BandEight64NoHoleUnequalWords

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bits

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Orders

variable {U V : Shore} {a : Fin 2}

/-- Both directions use one sign convention for each unordered
minority pair. No Fourier or rank condition enters this choice. -/
theorem oriented (hx : (keys U a).card = 6) (hy : (keys U (opp a)).card = 2)
    (hp : (keys V 0).card = 4) (hn : (keys V 1).card = 4) :
    ∃ L : Orders U V a, L.step ∈ sectionSteps := by
  have hn' : (keys V (opp 0)).card = 4 := by
    rw [show opp (0 : Fin 2) = 1 by decide,hn]
  let L : Orders U V a := ⟨(Finset.equivFinOfCardEq hx).symm,
    (Finset.equivFinOfCardEq hy).symm,(Finset.equivFinOfCardEq hp).symm,
    (Finset.equivFinOfCardEq hn').symm⟩
  have sign : ∀ d : K, d ≠ 0 → d ∈ sectionSteps ∨ -d ∈ sectionSteps := by decide
  rcases sign _ L.step_ne with h | h
  · exact ⟨L,h⟩
  · let T : Orders U V a := ⟨L.X,(Equiv.swap (0 : Fin 2) 1).trans L.Y,L.P,L.N⟩
    have t : T.step = -L.step := by
      simp only [step,T,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
      ring
    exact ⟨T,by rw [t]; exact h⟩

end Orders

namespace UnequalWord

end UnequalWord

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
