module

public import Cyc22SquareCross
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Alternating flexible sum restricted to a prescribed mask shape. -/
@[expose] def signedSlice (q : C22ProjectiveRoot) (m n : ℕ) : ℤ :=
  ∑ p ∈ shape m n, signedUnit p * flexible q p

private theorem swap_gain (q : C22ProjectiveRoot) (p : Masks) :
    signedUnit p * flexible q p = signedUnit p.swap * flexible q p.swap := by
  have h := deficit_swap q p
  rw [split_ordered,split_ordered,unit_swap,both_swap] at h
  rw [unit_swap]
  exact (add_left_cancel h).symm

private theorem swap_shape {p : Masks} {m n : ℕ} (hp : p ∈ shape m n) :
    p.swap ∈ shape n m :=
  mem_shape.mpr ⟨(mem_shape.mp hp).2,(mem_shape.mp hp).1⟩

theorem slice_swap (q : C22ProjectiveRoot) (m n : ℕ) :
    signedSlice q m n = signedSlice q n m := by
  unfold signedSlice
  refine Finset.sum_nbij' Prod.swap Prod.swap (fun _ hp => swap_shape hp)
    (fun _ hp => swap_shape hp) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  exact fun p _ => swap_gain q p

theorem slice_ordered (q : C22ProjectiveRoot) {m n : ℕ} (hmn : m ≤ n) :
    signedSlice q m n = ∑ p ∈ shape m n, restrictedScore q p := by
  unfold signedSlice
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hu,hv⟩ := mem_shape.mp hp
  have h : p.1.card ≤ p.2.card := by rw [hu,hv]; exact hmn
  rw [flexible,ite_eq_left h,trimmed,restrictedScore,deficit_sites q h]
  rw [signedUnit, mul_ite, mul_zero]

theorem slice_cross (q : C22ProjectiveRoot) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ 22) :
    signedSlice q m n = signedSlice q (22-n) (22-m) := by
  rw [slice_ordered q hmn,slice_ordered q (show 22-n ≤ 22-m by omega)]
  refine Finset.sum_nbij' cross cross (fun _ hp => cross_shape hp) ?_
    (fun p _ => cross_involutive p) (fun p _ => cross_involutive p)
    (fun p _ => (cross_restricted q p).symm)
  intro p hp
  have h := cross_shape hp
  rw [Nat.sub_sub_self (hmn.trans hn),Nat.sub_sub_self hn] at h
  exact h

theorem size_partition (q : C22ProjectiveRoot) :
    flexibleSum q = ∑ m ∈ Finset.range 23, ∑ n ∈ Finset.range 23, signedSlice q m n := by
  let I := Finset.range 23
  let k (p : Masks) := (p.1.card,p.2.card)
  let w (p : Masks) := signedUnit p * flexible q p
  have hmap : ∀ p ∈ (Finset.univ : Finset Masks), k p ∈ I ×ˢ I := by
    intro p _
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (shore_bound p.1)),
       Finset.mem_range.mpr (Nat.lt_succ_of_le (shore_bound p.2))⟩
  have hs (m n : ℕ) : ((Finset.univ : Finset Masks).filter fun p => k p = (m,n)) =
      shape m n := by
    apply Finset.ext
    intro p
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_shape]
    constructor
    · intro h
      exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    · intro h
      exact Prod.ext h.1 h.2
  calc
    _ = ∑ b ∈ I ×ˢ I, ∑ p ∈ Finset.univ with k p = b, w p :=
      (Finset.sum_fiberwise_of_maps_to (g := k) hmap w).symm
    _ = _ := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ => ?_
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hs]; rfl

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
