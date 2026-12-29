module

public import Cyc22CapComplete
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- False denotes squares. No colour contains the origin. -/
@[expose] def colour (c : Bool) : Keys :=
  if c then {2,6,7,8,10} else {1,3,4,5,9}

theorem colour_card : ∀ c, (colour c).card = 5 := by decide

theorem colour_nz : ∀ c, (0 : F) ∉ colour c := by decide

theorem colour_apart : ∀ c, Disjoint (colour c) (colour (!c)) := by decide

theorem colour_partition : ∀ c, colour c ∪ colour (!c) = Finset.univ.erase 0 := by
  decide

theorem colour_unique : Function.Injective colour := by
  intro a b
  exact (by decide : ∀ a b, colour a = colour b → a = b) a b

theorem colour_cover : ∀ t : F, t ≠ 0 → ∃ c, t ∈ colour c := by decide

theorem colour_test : ∀ c, ∀ t ∈ colour c, ∀ v : F, t^5 = v^5 → v ∈ colour c := by
  decide

theorem colour_push : ∀ c b, ∀ t ∈ colour b, pushed (colour c) t = colour (c != b) := by
  decide

/-- Reflection of a subset by subtraction from a fixed residue. -/
@[expose] def reflectKeys (y : F) (S : Keys) : Keys := S.image fun x => y-x

theorem reflect_twice (y : F) (S : Keys) : reflectKeys y (reflectKeys y S) = S := by
  simp [reflectKeys,Finset.image_image]

theorem reflect_card (y : F) (S : Keys) : (reflectKeys y S).card = S.card := by
  rw [reflectKeys]
  apply Finset.card_image_of_injective
  intro a b h
  simpa only [sub_sub_cancel] using congrArg (fun i => y-i) h

/-- Translate all elements of a subset by the stated residue. -/
@[expose] def unshift (h : F) (P : Keys) : Keys := P.image fun u => u+h

theorem recentre_unshift (h : F) (P : Keys) : recentre h (unshift h P) = P := by
  unfold recentre unshift
  rw [Finset.image_image]
  have hfn : (fun r : F => r-h) ∘ (fun u => u+h) = id := by
    funext u
    exact add_sub_cancel_right _ _
  rw [hfn,Finset.image_id]

theorem unshift_recentre (h : F) (P : Keys) : unshift h (recentre h P) = P := by
  simp [recentre,unshift,Finset.image_image,Function.comp_def]

theorem unshift_card (h : F) (P : Keys) : (unshift h P).card = P.card := by
  rw [unshift]
  apply Finset.card_image_of_injective
  intro a b e
  exact add_right_cancel e

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
