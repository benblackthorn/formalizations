module

public import Cyc22SevenSixExit
public import Cyc22SixPowerRotate
public import Cyc22SixColumnsPhysical

/-! Complete the actual two-overlap no-double insertion on the original labels. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem add_missing_square {q : C22ProjectiveRoot} {U V : Shore}
    (hp : (U,V) ∈ positiveSites q 8 9)
    (hm : majority U = 6) (hu : doubles U = 2) (hv : doubles V = 0) :
    ∃ (β δ : Fin 2) (z l : F), β.val + δ.val = 1 ∧ l ≠ 0 ∧
      (∀ r : F, z + l*r ∈ keys V β ↔ r^5 = -1) ∧
      (∀ r : F, z + l*r ∈ keys V δ ↔ r^5 = 1 ∧ r ≠ -2) ∧
      c22ActualSiteAtCRT δ (z + l*(-2)) ∉ V ∧
      (U,insert (c22ActualSiteAtCRT δ (z + l*(-2))) V) ∈ positiveSites q 8 10 := by
  obtain ⟨β, δ, z, l, hd, hl, hc, he⟩ := SixColumns.columns hp hm hv
  exact ⟨β, δ, z, l, hd, hl, hc, he, restore_rotated hp hm hu hd hl hc he⟩

theorem extend_two (q : C22ProjectiveRoot) : ExtendSix q 2 := by
  intro U V hp hm hu hv
  obtain ⟨_, δ, z, l, _, _, _, _, _, hs⟩ := add_missing_square hp hm hu hv
  exact ⟨insert (c22ActualSiteAtCRT δ (z + l*(-2))) V, Finset.subset_insert _ _, hs⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower
