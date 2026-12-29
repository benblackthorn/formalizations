module

public import Cyc22DigitsLabelCentralFlatReflect
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (sign sign_neg)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {x y z k : F}

/-- The mark of z has zero second component; its first component
is sign(y−z), so remove z only after separating the two classes. -/
@[expose] def skewSites (y z k : F) : Keys :=
  (markSites y k \ diagonalSites y z).erase z

/-- Skew sites marked by the forward displacement of the endpoints. -/
abbrev largeFibre (y z : F) := skewSites y z (z-y)
/-- Skew sites marked by the backward displacement of the endpoints. -/
abbrev smallFibre (y z : F) := skewSites y z (y-z)

theorem skew_mem :
    x ∈ skewSites y z k ↔ x ≠ z ∧ x ∈ markSites y k ∧ ¬diagonal y z x := by
  rw [skewSites,Finset.mem_erase,Finset.mem_sdiff,diag_mem]

theorem second_mark (hk : k ≠ 0) (hx : x ∈ skewSites y z k) :
    hit x z = -sign k := by
  obtain ⟨hz,hm,hd⟩ := skew_mem.mp hx
  have hn : x ∉ markSites z k :=
    fun h => hd ((mark_mem.mp hm).trans (mark_mem.mp h).symm)
  exact (mark_mem.mp ((mark_choice hk hz.symm).resolve_left hn)).trans (sign_neg k)

theorem large_size (hyz : y ≠ z) : (largeFibre y z).card = 3 := by
  have hk := sub_ne_zero.mpr hyz.symm
  have hn : z ∉ markSites y (z-y) := by
    intro hz
    have he : z ∈ markSites y (-(z-y)) := by
      rw [mark_mem,neg_sub]
    exact Finset.disjoint_left.mp (marks_disjoint y hk) hz he
  have hm : z ∉ markSites y (z-y) \ diagonalSites y z :=
    fun hz => hn (Finset.mem_sdiff.mp hz).1
  rw [largeFibre,skewSites,Finset.erase_eq_of_notMem hm,Finset.card_sdiff,
    mark_size y hk,halves hyz hk]

theorem small_size (hyz : y ≠ z) : (smallFibre y z).card = 2 := by
  have hk := sub_ne_zero.mpr hyz
  have hm : z ∈ markSites y (y-z) \ diagonalSites y z :=
    Finset.mem_sdiff.mpr ⟨mark_mem.mpr rfl,
      fun hd => (diag_avoids hyz (diag_mem.mp hd)).2 rfl⟩
  rw [smallFibre,skewSites,Finset.card_erase_of_mem hm,Finset.card_sdiff,
    mark_size y hk,halves hyz hk]

theorem skew_separate (y z k : F) : Disjoint (diagonalSites y z) (skewSites y z k) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ => (skew_mem.mp h₂).2.2 (diag_mem.mp h₁)

theorem skew_disjoint (hyz : y ≠ z) : Disjoint (largeFibre y z) (smallFibre y z) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hl hs
  have hs' := (skew_mem.mp hs).2.1
  rw [← neg_sub z y] at hs'
  exact Finset.disjoint_left.mp (marks_disjoint y (sub_ne_zero.mpr hyz.symm))
    (skew_mem.mp hl).2.1 hs'

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
