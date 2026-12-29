module

public import Cyc22PaleyBandSixUpperReturnColumns
public import Cyc22PaleyBandSixUpperReturnLong
public import Cyc22PaleyBandSixCubicFresh
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Return

attribute [local irreducible] children oddPairs Cubic.family cut

/-- Union of four-majority child masks, odd pairs and the cubic family. -/
abbrev FourPart (U V : Shore) : Prop :=
  ((U,V) ∈ children ∧ majority U = 4) ∨ (U,V) ∈ oddPairs ∨ (U,V) ∈ Cubic.family

/-- A shell need not have fresh columns. The original, ordered V
chooses the old class before the sign-asymmetric fresh class. -/
theorem shell_part (s : F) (i : Fin 5) (t : Bool) {M : Keys} {V : Shore}
    (hm : M.card = 4) (x : Quartic M 0 1 0 9) (hv : V ∈ Cubic.columns)
    (hu : majority (facing (arcs s (fourRay i) M) (shorter s (fourRay i)) t) = 4) :
    FourPart (facing (arcs s (fourRay i) M) (shorter s (fourRay i)) t) V := by
  by_cases ho : V ∈ Cubic.oldColumns
  · rw [Cubic.oldColumns,Finset.mem_union] at ho
    rcases ho with h|h
    · refine .inl ⟨?_,hu⟩
      rw [children,mem_shadowProduct]
      refine ⟨long_row s i t hm ?_,h⟩
      intro z hz
      rw [mul_assoc,short_roots x hz,mul_zero]
    · refine .inr (.inl ?_)
      rw [oddPairs,Finset.mem_product]
      exact ⟨brace_row s i t hm x,h⟩
  · refine .inr (.inr ?_)
    rw [Cubic.family,Finset.mem_product,Cubic.newColumns,Finset.mem_sdiff]
    exact ⟨small_row s i t hm x,hv,ho⟩

end Return

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
