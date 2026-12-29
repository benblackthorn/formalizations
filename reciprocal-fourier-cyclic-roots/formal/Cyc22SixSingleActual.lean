module

public import Cyc22SevenSixExit
public import Cyc22SixSingleChart
public import Cyc22SixSingleWitness
public import Cyc22SixSingleSpectrum
import Cyc22SixColumnsPhysical

/-! The physical one-double parent with the same root, row and exact added minority site. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The omitted short site is exactly [δ,z−2d] in the supplied physical
column convention. This is a statement on the original ordered pair. -/
theorem attach_original {q : C22ProjectiveRoot} {U V : Shore}
    (hp : (U,V) ∈ positiveSites q 8 9) (hm : majority U = 6) (hu : doubles U = 1)
    (β δ : Fin 2) (z d : F) (hs : β.val + δ.val = 1) (hd : d ≠ 0)
    (h₀ : ∀ r : F, z+d*r ∈ keys V β ↔ r^5 = -1)
    (h₁ : ∀ r : F, z+d*r ∈ keys V δ ↔ r^5 = 1 ∧ r ≠ -2) :
    c22ActualSiteAtCRT δ (z-2*d) ∉ V ∧
      (U,insert (c22ActualSiteAtCRT δ (z-2*d)) V) ∈ positiveSites q 8 10 := by
  obtain ⟨α,y,k,hr,hoff,hN⟩ := original_rows (row_count hp) hm hu
  obtain ⟨hl,ho⟩ := offset_keys hs hd h₀ h₁
  obtain ⟨D,hc,hpwr⟩ := original_columns ho hl
  obtain ⟨C,b,h⟩ := actual_equations hp hr hoff hN hc hpwr
  have hsite : extra β z (d*(-2)) true = c22ActualSiteAtCRT δ (z-2*d) := by
    have he : opposite β = δ := by
      revert hs
      fin_cases β <;> fin_cases δ <;> decide
    change c22ActualSiteAtCRT (opposite β) (z+d*(-2)) = _
    rw [he, show z+d*(-2) = z-2*d by ring]
  rw [← hsite]
  exact parent_of_power hp hr hoff hc hpwr h

/-- No rank, affine chart, signed solution, count or deletion premise. -/
theorem extend (q : C22ProjectiveRoot) : ExtendSix q 1 := by
  intro U V hp hm hu hv
  obtain ⟨β,δ,z,d,hs,hd,h₀,h₁⟩ := SixColumns.columns hp hm hv
  have hw := attach_original hp hm hu β δ z d hs hd h₀ h₁
  exact ⟨insert (c22ActualSiteAtCRT δ (z-2*d)) V, Finset.subset_insert _ _, hw.2⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
