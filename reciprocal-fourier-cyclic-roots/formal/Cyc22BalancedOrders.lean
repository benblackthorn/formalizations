module

import Cyc22EraseSplitPower
import Cyc22DigitsLabelCentralFlatQuadTrace
public import Cyc22BalancedNormalized

/-!
# Why the tenth degree is constant and only the lower degrees vanish
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.QuadJets
  renaming small_trace → powers_low

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
  renaming ten → powers_ten

variable {c : Cut} {h : Tab}

theorem Lift.long_low (s : Lift c h) {n : ℕ} (hn : n < 10)
    (d : F) (hd : d ∈ c.L) : poly (coeff h 1 n) n d = 0 := by
  obtain ⟨b,hb⟩ := s.long
  rw [normalized h 1 (le_of_lt hn), price]
  simp only [hb d hd, ← Finset.sum_mul, powers_low n hn, zero_mul, mul_zero]

theorem Lift.long_top (s : Lift c h) : ∃ b : ℤ, (∀ d ∈ c.L, ∀ i, takeAt 1 h d i = b) ∧
    ∀ d ∈ c.L, poly (coeff h 1 10) 10 d = fi 10 * (-1 * (b : F)) := by
  obtain ⟨b,hb⟩ := s.long
  refine ⟨b,hb,?_⟩
  intro d hd
  rw [normalized h 1 (by decide : 10 ≤ 10), price]
  simp only [hb d hd, ← Finset.sum_mul, powers_ten]

theorem Lift.short_eq (s : Lift c h) {n : ℕ} (hn : n ≤ 10) (d : F) (hd : d ∈ c.N)
    (e : F) (he : e ∈ c.N) :
    poly (coeff h c.sign n) n d = poly (coeff h c.sign n) n e := by
  rw [normalized h c.sign hn, normalized h c.sign hn, price, price]
  simp only [s.short d hd e he]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
