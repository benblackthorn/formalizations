module

public import Cyc22BandEightOneRepeatPhysicalChartLabels

import Mathlib.Data.Finset.Powerset

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open scoped BigOperators
open AdjFold.Twelve (opp)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Unlike the disjoint chart, the omitted five rows exclude both
normalized short endpoints. The pool, not its cardinality alone, is
part of the native nested-row model. -/
@[expose] def nestedNormalizedRowCharts : Finset (Finset K) :=
  ((({-1,1} : Finset K)ᶜ).powersetCard 5).filter fun Z => (∑ x ∈ Z,x) = 0

/-- The exact two original physical row repeats are equivalent to the
literal short-row key set lying in the majority layer. -/
theorem NativeLabels.nested_rows_of_doubles_two
    {U V : Shore} {α β : Fin 2} {h : K} (L : NativeLabels U V α β h)
    (doubled : doubles U = 2) : keys U (opp α) ⊆ keys U α := by
  have cardY : (keys U (opp α)).card = 2 := by
    rw [← Fintype.card_coe,← Fintype.card_congr L.y]
    decide
  have hits : (keys U α ∩ keys U (opp α)).card = 2 := by
    have hα : α = 0 ∨ α = 1 := (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) α
    rcases hα with rfl | rfl
    · rw [show opp (0 : Fin 2) = 1 by decide,key_inter,doubled]
    · rw [show opp (1 : Fin 2) = 0 by decide,Finset.inter_comm,key_inter,doubled]
  have eq : keys U α ∩ keys U (opp α) = keys U (opp α) := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.inter_subset_right
    · rw [hits,cardY]
  rw [← eq]
  exact Finset.inter_subset_left

/-- Same rooted signed determinant implies the original common mean,
and the literal nested five-row chart has zero mean and avoids the
two actual normalized endpoints. No disjoint modular screen enters. -/
theorem NativeLabels.positive_nested_normalized_row_mem
    {U V : Shore} {α β : Fin 2} {h : K} (L : NativeLabels U V α β h)
    (q : C22ProjectiveRoot) (positive : (U,V) ∈ positiveSites q 8 8)
    (shared : keys V β ∩ keys V (opp β) = {h}) (major : (keys U α).card = 6)
    (doubled : doubles U = 2) :
    let R := oneRepeatEndpointNormalize (L.y 0).val (L.y 1).val
    ((keys U α)ᶜ).image R ∈ nestedNormalizedRowCharts := by
  classical
  let R := oneRepeatEndpointNormalize (L.y 0).val (L.y 1).val
  have inj : Function.Injective R := oneRepeatEndpointNormalize_inj L.distinctY
  have ends := oneRepeatEndpointNormalize_ends L.distinctY
  have nested := L.nested_rows_of_doubles_two doubled
  have mean := oneRepeat_mean_of_W_main_low_zeros
    (fun i => (L.z i).val) (fun i => (L.a i).val)
    (L.y 0).val (L.y 1).val h (L.e 0).val (L.e 1).val (∑ x ∈ keys U α,x)
    (Subtype.val_injective.comp L.z.injective) (Subtype.val_injective.comp L.a.injective)
    (fun i => L.avoid i 0) (fun i => L.avoid i 1) L.distinctY
    (L.notShared 0) (L.notShared 1) L.distinctE L.complementSum
    ⟨L.positive_W_low q positive shared (d := 11) (by decide),
     L.positive_W_low q positive shared (d := 12) (by decide)⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,
    row_centered_from_mean L.distinctY major mean⟩
  · intro u hu
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hu
    apply Finset.mem_compl.mpr
    intro forbidden
    rcases Finset.mem_insert.mp forbidden with e | e
    · have hit : x = (L.y 0).val := inj (eq.trans (e.trans ends.1.symm))
      exact Finset.mem_compl.mp hx (hit.symm ▸ nested (L.y 0).property)
    · have hit : x = (L.y 1).val :=
        inj (eq.trans ((Finset.mem_singleton.mp e).trans ends.2.symm))
      exact Finset.mem_compl.mp hx (hit.symm ▸ nested (L.y 1).property)
  · rw [Finset.card_image_of_injective _ inj,Finset.card_compl,major]
    decide

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
