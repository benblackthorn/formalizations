module

public import Cyc22DigitsLabelCentralFlatWordSites
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {C D : Keys} {h a : F}

theorem synth_out (q : C22ProjectiveRoot) (p : Transversal C D h a)
    (M : Signal) (r : F) :
    (r ∈ D →
      ft q (synth q (target a h M)+synth q M) r = 22*M r ∧
      ft q (synth q (target a h M)-synth q M) r = 0) ∧
    (r ∉ D →
      ft q (synth q (target a h M)+synth q M) r = 0 ∧
      ft q (synth q (target a h M)-synth q M) r = (-22)*M r) := by
  rw [ft_add,ft_sub,Pi.add_apply,Pi.sub_apply,ft_synth,ft_synth]
  constructor
  · intro hr
    rw [target_negative p M hr]
    constructor <;> ring
  · intro hr
    have ht : r ∈ C ∪ D := by rw [p.full]; exact Finset.mem_univ _
    rw [target_positive p M ((Finset.mem_union.mp ht).resolve_right hr)]
    constructor <;> ring

/-- Every live frequency of M contributes exactly one physical
output: plus on the minority keys D, minus on the majority keys C. -/
theorem synth_partition (q : C22ProjectiveRoot) (p : Transversal C D h a) (M : Signal) :
    live (ft q (synth q (target a h M)+synth q M)) = (live M).filter (fun r => r ∈ D) ∧
    live (ft q (synth q (target a h M)-synth q M)) = (live M).filter (fun r => r ∉ D) := by
  have h₀ : (22 : ℂ) ≠ 0 := by norm_num
  have h₁ : (-22 : ℂ) ≠ 0 := by norm_num
  constructor
  · ext r
    rw [live_mem,Finset.mem_filter,live_mem]
    by_cases hr : r ∈ D
    · rw [((synth_out q p M r).1 hr).1]
      exact ⟨fun he => ⟨fun e => he (by rw [e,mul_zero]),hr⟩,fun h => mul_ne_zero h₀ h.1⟩
    · exact ⟨fun he => (he (((synth_out q p M r).2 hr).1)).elim,fun h => (hr h.2).elim⟩
  · ext r
    rw [live_mem,Finset.mem_filter,live_mem]
    by_cases hr : r ∈ D
    · exact ⟨fun he => (he (((synth_out q p M r).1 hr).2)).elim,fun h => (h.2 hr).elim⟩
    · rw [((synth_out q p M r).2 hr).2]
      exact ⟨fun he => ⟨fun e => he (by rw [e,mul_zero]),hr⟩,fun h => mul_ne_zero h₁ h.1⟩

theorem synth_count (q : C22ProjectiveRoot) (p : Transversal C D h a) (M : Signal) :
    (live (ft q (synth q (target a h M)+synth q M))).card +
      (live (ft q (synth q (target a h M)-synth q M))).card = (live M).card := by
  obtain ⟨hh,hm⟩ := synth_partition q p M
  rw [hh,hm]
  exact Finset.card_filter_add_card_filter_not _

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
