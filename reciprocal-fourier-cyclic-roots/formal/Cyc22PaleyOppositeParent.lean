module

public import Cyc22PaleyOppositeFixed
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- With this minority pair only 0 and 1 can be a parent centre.
Neither centre has a complete colour on the five common omitted sites. -/
theorem no_seed_parent (r : RowParam) : ¬ rowCode r ⊆ oppositeU := by
  rcases r with ⟨y,b,o⟩
  intro hs
  have he := subkeys hs 0
  have ho := subkeys hs 1
  rw [paley_opposite_keys.1] at he
  rw [paley_opposite_keys.2.1] at ho
  cases o
  · simp only [rowCode,pack_even,pack_odd] at he ho
    have hy := ho (Finset.mem_singleton_self y)
    have hn : ∀ z ∈ ({0,1} : Keys), ∀ c, ¬ majorKeys z c ⊆ oppositeX := by decide
    exact hn y hy b he
  · simp only [rowCode,pack_odd] at ho
    have h := Finset.card_le_card ho
    rw [major_size,show ({0,1} : Keys).card = 2 by decide] at h
    omega

theorem no_cell_parent {U : Shore} (hu : U ∈ fullCell oppositeU) (r : RowParam) :
    ¬ rowCode r ⊆ U := by
  intro h
  obtain ⟨g,s,e⟩ := full_move (full_symm hu)
  obtain ⟨t,ht⟩ := move_old_row g s r
  have hk := move_submask g s h
  rw [e,← ht] at hk
  exact no_seed_parent t hk

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
