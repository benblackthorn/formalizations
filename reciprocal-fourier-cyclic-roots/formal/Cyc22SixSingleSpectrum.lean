module

public import Cyc22SixSingleReadings
public import Cyc22SixSingleInsert

/-! Original signed child and the one oriented column power mask imply the receiver input. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore} {M D : Finset F}
  {α β : Fin 2} {y k z l t : F} {C : F → ℂ} {b : ℂ}

private theorem direction_of_prices (ht : t ∈ gaps M y k)
    (hr : price q D l t = price q D l (-k)) {r : ℂ}
    (ha : price q D l (k+t) = r) :
    Direction q M D y k l true (price q D l (-k)) r t := by
  refine ⟨gaps_missing ht, ?_, ?_⟩
  · change moment q D t = price q D l (-k) - capWave q (l*t)
    rw [← hr, price]
    ring
  change moment q D (k+t) = r - capWave q (l*(k+t))
  rw [← ha, price]
  ring

/-- The four missing residues and the two period readings are derived;
neither a prime digit test nor an inserted column is an input. -/
theorem spectrum_of_power (hr : RowsAt U M α y k) (hoff : y+k ∉ M)
    (hc : ColumnsAt V D β z l) (hd : PowerMask D l) (ho : OldEquations q M D y k l C b) :
    Spectrum q M D y k l true := by
  obtain ⟨hk, hm, hy, _⟩ := hr
  have hl := hc.1
  have hd' := hc.2.1
  have hp := (row_period q hd hl hk hm hy hoff hd' ho).2
  obtain ⟨u,hu,v,hv,w,hw,huv,he,hn⟩ :=
    read_neighbours q hd hl hk hd' hy (gaps_card hm hoff) hp
  exact ⟨price q D l (-k), price q D l (k+u), price q D l (k+w), u, v, w, hn,
    fun h => huv (mul_left_cancel₀ hl (wave_separates q h)),
    direction_of_prices hu (hp u hu) rfl,
    direction_of_prices hv (hp v hv) he.symm,
    direction_of_prices hw (hp w hw) rfl⟩

/-- Recover the actual parent on U; the child is not replaced by a normalized pair. -/
theorem parent_of_power (hp : (U,V) ∈ positiveSites q 8 9)
    (hr : RowsAt U M α y k) (hoff : y+k ∉ M)
    (hc : ColumnsAt V D β z l) (hd : PowerMask D l) (ho : OldEquations q M D y k l C b) :
    extra β z l true ∉ V ∧ (U,insert (extra β z l true) V) ∈ positiveSites q 8 10 :=
  attach hp hr hc ho (spectrum_of_power hr hoff hc hd ho)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
