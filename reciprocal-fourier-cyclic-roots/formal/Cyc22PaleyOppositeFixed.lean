module

public import Cyc22PaleyOppositeMotion
import Mathlib.Data.Finset.Insert
import Mathlib.Algebra.Ring.Units

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem fixed_pair_slope (g : C22OrbitMotion)
    (hg : ({0,1} : Keys).image (siteAffine g) = {0,1}) :
    g = (1,0) ∨ g = (-1,1) := by
  have hs (x : F) (hx : x ∈ ({0,1} : Keys)) : siteAffine g x ∈ ({0,1} : Keys) := by
    rw [← hg]
    exact Finset.mem_image_of_mem _ hx
  have ha := hs 0 (by decide)
  have hb := hs 1 (by decide)
  simp only [siteAffine,mul_zero,zero_add,mul_one,Finset.mem_insert,Finset.mem_singleton]
    at ha hb
  have hn := c22OrbitMotion_ne_zero g
  rcases ha with h|h
  · rw [h,add_zero] at hb
    exact .inl (Prod.ext (Units.ext (hb.resolve_left hn)) h)
  · rw [h] at hb
    have hi : (g.1 : F)+1 ≠ 1 := by
      intro he
      exact hn (add_right_cancel (he.trans (zero_add _).symm))
    have he := eq_neg_of_add_eq_zero_left (hb.resolve_right hi)
    exact .inr (Prod.ext (Units.ext he) h)

theorem opposite_stabilizer :
    c22OrbitStabilizer oppositeU = {(1,0),(-1,1)} := by
  apply Finset.ext
  intro g
  simp only [c22OrbitStabilizer,c22OrbitFibre,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hg
    have he := congrArg (fun U => keys U 1) hg
    change keys (c22OrbitMove g 0 oppositeU) 1 = keys oppositeU 1 at he
    rw [move_key g 0 1 1 (by decide),paley_opposite_keys.2.1] at he
    exact fixed_pair_slope g he
  · rintro (rfl|rfl)
    · exact c22OrbitMove_id _
    · decide

theorem opposite_cell_size : (fullCell oppositeU).card = 110 := by
  have hh : c22OrbitWidth oppositeU 0 ≠ c22OrbitWidth oppositeU 1 := by decide
  rw [fullCell_eq,Finset.card_union_of_disjoint (c22OrbitLayer_disjoint _ hh),
    c22OrbitLayer_card,c22OrbitLayer_card,opposite_stabilizer]
  decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
