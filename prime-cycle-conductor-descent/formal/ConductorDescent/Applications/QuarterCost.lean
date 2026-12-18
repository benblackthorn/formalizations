module

public import ConductorDescent.Applications.QuarterGate

/-!
# Bounding the number of admitted records

Every admitted record reads a bit from the compact table
of one actual parent. For each parent the receipt supplies
a bound on the size of this set of pairs.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The scalar test for this group of parity parents. -/
@[expose]
noncomputable def trial (g : Group) (ds : Book) := Scalar.test (pivot g) (score g ds)

variable {g : Group} {ds : Book} {r i a b : ℕ}

theorem accepted (h : (trial g ds).admits r) :
    holds ds (place r) (first r) (second r) = true ∧
      score g ds r = orient g (place r) (first r) (second r) := by
  have hl : score g ds r < Scalar.limit := h.2
  rw [score_eq] at hl ⊢
  split at hl
  · next hh => exact ⟨hh,ite_eq_left hh⟩
  exact (Nat.lt_irrefl _ hl).elim

private theorem indexed (h : holds ds i a b = true) : i < ds.length := by
  by_contra! hn
  have hh := ((holds_iff ds i a b).mp h).2.2
  rw [row, List.getD_eq_getElem?_getD, List.getElem?_eq_none hn] at hh
  change (0 : ℕ).testBit (Positive.address a b) = true at hh
  simp at hh

private def support (ds : Book) (i : ℕ) :=
  (Finset.range 462 ×ˢ Finset.range 462).filter fun p =>
    (expand 8192 (row ds i).1).testBit (Positive.address p.1 p.2) = true

theorem Paid.boundary (h : Paid g ds) :
    ∃ S : Finset ℕ, S.card ≤ price ds ∧ ∀ r, (trial g ds).admits r → r ∈ S := by
  let f (i : ℕ) (p : ℕ × ℕ) := code i p.1 p.2
  refine ⟨(Finset.range ds.length).biUnion (fun i => (support ds i).image (f i)),?_,?_⟩
  · rw [price, Grid.total_eq]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i hi => ?_)
    exact Finset.card_image_le.trans
      (Positive.bounded (h.done i (Nat.zero_le _) (Finset.mem_range.mp hi)))
  intro r hr
  have hh := (accepted hr).1
  refine Finset.mem_biUnion.mpr ⟨place r,Finset.mem_range.mpr (indexed hh),?_⟩
  rw [Finset.mem_image]
  refine ⟨(first r,second r),?_,code_eq r⟩
  simpa only [support, Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_assoc] using
    (holds_iff _ _ _ _).mp hh

end ConductorDescent.Pentagon.Quarter
