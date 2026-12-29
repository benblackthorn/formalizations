module

public import Cyc22PaleyEightSeven
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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

/-- Sum of the indicated powers over the positive set. -/
@[expose] def unsignedPower (P : Keys) (k : ℕ) : F := ∑ i ∈ P, i^k

/-- Difference of the power sums on the two signed sets. -/
@[expose] def wordPower (P N : Keys) (k : ℕ) : F :=
  signSum P N (fun i => i^k)

theorem OneHole.zero_site {P N : Keys} {h : F} (a : OneHole P N h) : h ∉ P :=
  fun e => Finset.notMem_erase h _
    (a.all_but ▸ (show h ∈ P ∪ N from Finset.mem_union.mpr (.inl e)))

theorem OneHole.origin {P N : Keys} {h : F} (a : OneHole P N h) :
    OneHole (recentre h P) (recentre h N) 0 := by
  refine ⟨a.balanced.pos,a.balanced.neg,a.balanced.apart,?_⟩
  rw [recentre,recentre,← Finset.image_union,a.all_but]
  apply Finset.ext
  intro i
  rw [Finset.mem_image,Finset.mem_erase,and_iff_left (Finset.mem_univ _)]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact sub_ne_zero.mpr (Finset.mem_erase.mp hx).1
  · intro hne
    refine ⟨i+h,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,add_sub_cancel_right _ _⟩
    exact fun e => hne (add_right_cancel (e.trans (zero_add h).symm))

private theorem full_five : ∀ k : Fin 5,
    unsignedPower (Finset.univ.erase 0) (k.val+1) = 0 := by decide

theorem wordPower_read {P N : Keys} (a : OneHole P N 0) (k : ℕ) (hk : k < 5) :
    wordPower P N (k+1) = 2 * unsignedPower P (k+1) := by
  have h : unsignedPower (Finset.univ.erase 0) (k+1) = 0 := full_five ⟨k,hk⟩
  rw [unsignedPower,← a.all_but,Finset.sum_union a.separate] at h
  rw [wordPower,signSum,unsignedPower,eq_neg_of_add_eq_zero_right h,sub_neg_eq_add,two_mul]

theorem wordPower_flip (P N : Keys) (k : ℕ) :
    wordPower N P k = -wordPower P N k := by
  rw [wordPower,wordPower,signSum,signSum,neg_sub]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
