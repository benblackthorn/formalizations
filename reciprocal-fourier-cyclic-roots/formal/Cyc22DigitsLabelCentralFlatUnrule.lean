module

public import Cyc22DigitsLabelCentralFlatChartBank
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- No division in the restoration of an original label. -/
@[expose] def unrule (a b i : F) : F := a+(b-a)*i

/-- Key set transported back from normalized endpoint coordinates. -/
abbrev restoreSet (a b : F) (C : Keys) := C.image (unrule a b)

variable {a b u v : F} {C : Keys}

theorem unrule_inj (h : a ≠ b) : Function.Injective (unrule a b) :=
  (rulerEquiv h).symm.injective

theorem rule_after (h : a ≠ b) (x : F) : ruler a b (unrule a b x) = x :=
  (rulerEquiv h).apply_symm_apply x

theorem rule_before (h : a ≠ b) (x : F) : unrule a b (ruler a b x) = x :=
  (rulerEquiv h).symm_apply_apply x

/-- In the column chart a=v (hole), b=u (double), not
the other way around. -/
theorem chart_restore (huv : u ≠ v) (C : Keys) :
    chart u v (restoreSet v u C) = C := by
  simp only [chart,restoreSet,Finset.image_image,Function.comp_def,rule_after huv.symm,
    Finset.image_id']

theorem restore_chart (huv : u ≠ v) (N : Keys) :
    restoreSet v u (chart u v N) = N := by
  simp only [chart,restoreSet,Finset.image_image,Function.comp_def,rule_before huv.symm,
    Finset.image_id']

theorem restore_band (huv : u ≠ v) (hc : InBand 1 0 C) : InBand u v (restoreSet v u C) := by
  have he := congrArg Finset.card (chart_restore huv C)
  rw [chart_card huv] at he
  have hm {r : F} (hr : r ∈ restoreSet v u C) : ruler v u r ∈ C := by
    have h : ruler v u r ∈ chart u v (restoreSet v u C) := Finset.mem_image_of_mem _ hr
    rw [chart_restore huv] at h
    exact h
  refine ⟨⟨huv,?_,?_⟩,by rw [he]; exact hc.lower,by rw [he]; exact hc.upper⟩
  · exact fun hr => hc.un ((ruler_end huv.symm) ▸ hm hr)
  · exact fun hr => hc.vn ((ruler_start v u) ▸ hm hr)

theorem restore_pairs (h : a ≠ b) : keyPairs.image (restoreSet a b) = keyPairs := by
  ext T
  rw [Finset.mem_image,pairs_mem]
  constructor
  · rintro ⟨S,hs,rfl⟩
    rw [restoreSet,Finset.card_image_of_injective _ (unrule_inj h)]
    exact pairs_mem.mp hs
  · intro ht
    exact ⟨chart b a T,pairs_mem.mpr ((chart_card h.symm T).trans ht),
      restore_chart h.symm T⟩

theorem reprice_pairs (h : a ≠ b) (g : Keys → ℤ) :
    ∑ T ∈ keyPairs, g T = ∑ T ∈ keyPairs, g (restoreSet a b T) := by
  calc
    _ = ∑ T ∈ keyPairs.image (restoreSet a b), g T := by rw [restore_pairs h]
    _ = _ := Finset.sum_image (Finset.image_injective (unrule_inj h)).injOn

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
