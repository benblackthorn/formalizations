module

public import Cyc22PaleyDelayForcing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Lemmas

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {P N T : Keys} {c d : F}

theorem gap_three_orders (h : GapOrders P N T c d) (hd : d ≠ 0) (hc : T.card = 5)
    (j : ℕ) (hj : j ≤ 2) : signSum P N (gapBlock c j) = 0 := by
  obtain ⟨t,ht,u,hu,E,he,hv⟩ := three_left hc
  obtain ⟨v,h₁,h₂⟩ := shifted_linear_choice t u d he
  obtain ⟨w,h₃,h₄⟩ := shifted_quadratic_choice t u d he
  have ha := gap_first h hd ht hu (hv v h₁).1 (hv v h₁).2
  have hb := gap_second h hd ht hu (hv v h₁).1 (hv v h₁).2 h₂ ha
  have hz := gap_third h hd ht hu (hv w h₃).1 (hv w h₃).2 h₄ ha hb
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hz

theorem erase_common (b : SplitNine P N) (hc : c ∈ P) : TripleGap (P.erase c) N 0 1 c := by
  have hn := Finset.disjoint_left.mp b.apart hc
  have hu : c ∈ P ∪ N := Finset.mem_union.mpr (.inl hc)
  rw [b.covers,interiorNine] at hu
  obtain ⟨h₁,h₀⟩ := Finset.mem_erase.mp hu
  refine ⟨by rw [Finset.card_erase_of_mem hc,b.big],b.small,?_,zero_ne_one,
    (Finset.mem_erase.mp h₀).1.symm,h₁.symm,?_⟩
  · exact Finset.disjoint_left.mpr fun i hi => Finset.disjoint_left.mp b.apart
      (Finset.mem_erase.mp hi).2
  apply Finset.ext
  intro i
  by_cases he : i = c
  · simp [he,hn]
  have hs : i ∈ P.erase c ∪ N ↔ i ∈ P ∪ N := by simp [he]
  rw [Finset.mem_compl,hs,b.covers,interiorNine]
  by_cases h : i = 0
  · simp [h]
  simp [h,he]

theorem no_gap_line {q : C22ProjectiveRoot} (b : SplitNine P N)
    (hc : c ∈ P) (hd : d ≠ 0) (ht : T.card = 5) (h : GapLine q P N T c d) : False := by
  apply no_triple_gap (erase_common b hc)
  intro j hj
  have hs := gap_three_orders (gap_orders h) hd ht j hj
  have he : gapBlock c j c = 0 := by simp [gapBlock,gapKernel]
  rw [signSum,← Finset.add_sum_erase _ _ hc,he,zero_add] at hs
  exact hs

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
