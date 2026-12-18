module

public import ConductorDescent.Applications.DifferenceSpan

/-!
# Completing the two normalized masks

Sort the remaining sites by their integer representatives. For four
sites on the lower side only one extra site has to be chosen.
-/

public section

namespace ConductorDescent.DifferenceTests

variable {z : ZMod 29} {S T : Finset (ZMod 29)}

theorem triple_size (h : Normal z) : ({0, 1, z} : Finset (ZMod 29)).card = 3 := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem ordered_pair {U : Finset (ZMod 29)} (h : U.card = 2) :
    ∃ x y : ZMod 29, x.val < y.val ∧ U = {x, y} := by
  obtain ⟨x, y, hx, rfl⟩ := Finset.card_eq_two.mp h
  have hn := (ZMod.val_injective 29).ne hx
  rcases lt_or_gt_of_ne hn with hl | hl
  · exact ⟨x, y, hl, rfl⟩
  exact ⟨y, x, hl, Finset.pair_comm _ _⟩

theorem extend_pair (hz : Normal z) (h : {0, 1, z} ⊆ S) (hs : S.card = 5) :
    ∃ x y : ZMod 29, x ∉ ({0, 1, z} : Finset (ZMod 29)) ∧
      y ∉ ({0, 1, z} : Finset (ZMod 29)) ∧ x.val < y.val ∧ S = firstRow z x y := by
  obtain ⟨x, y, hl, he⟩ := ordered_pair (U := S \ {0, 1, z})
    (by rw [Finset.card_sdiff_of_subset h, hs, triple_size hz])
  have hu := Finset.union_sdiff_of_subset h
  rw [he] at hu
  refine ⟨x, y, ?_, ?_, hl, hu.symm⟩
  · exact (Finset.mem_sdiff.mp (show x ∈ S \ {0, 1, z} by rw [he]; simp)).2
  · exact (Finset.mem_sdiff.mp (show y ∈ S \ {0, 1, z} by rw [he]; simp)).2

/-- For |S| = 5 and |T| = 4 or 5, suppose the masks share a normalized triple
and have at most |S| + |T| distinct differences. An affine map puts those
differences in an interval of length fifteen. -/
theorem shared_triple (hz : Normal z) (hs : {0, 1, z} ⊆ S) (ht : {0, 1, z} ⊆ T)
    (hs' : S.card = 5) (ht' : T.card = 4 ∨ T.card = 5)
    (hl : (differenceSet S T).card ≤ 5 + T.card) :
    InArc (differenceSet S T) := by
  obtain ⟨x, y, hx, hy, ho, rfl⟩ := extend_pair hz hs hs'
  rcases ht' with ht' | ht'
  · obtain ⟨u, he⟩ := (Finset.card_eq_one (s := T \ {0, 1, z})).mp
      (by rw [Finset.card_sdiff_of_subset ht, ht', triple_size hz])
    have hu := (Finset.mem_sdiff.mp (show u ∈ T \ {0, 1, z} by rw [he]; simp)).2
    have hd := Finset.sdiff_union_of_subset ht
    rw [he, Finset.singleton_union] at hd
    rw [ht', ← hd] at hl
    rw [← hd]
    exact four hz hx hy ho hu hl
  obtain ⟨v, u, hv, hu, hv', he⟩ := extend_pair hz ht ht'
  have hd : T = insert v (insert u {0, 1, z}) := by
    rw [he, firstRow, Finset.union_comm, Finset.insert_union, Finset.singleton_union]
  rw [ht', hd] at hl
  rw [hd]
  exact five hz hx hy ho hu hv hv' hl

end ConductorDescent.DifferenceTests
