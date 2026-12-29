module

public import Cyc22L198CovectorOverlap

public section

/- Uniqueness in a specified coordinate chart is a consequence of
   the two line requirements in the literal definition of a circuit. -/
namespace RF.CyclicRootRoles.At22.Literal
open scoped BigOperators Classical
open Overlap (ev rec_value inverse_unique in_closure)
noncomputable section
variable {h : Weight} {i : G} {m : Mark} {z z' : Pair} {r r' : Mask}

theorem vanishing (hz : reads z r) : commonZero r z.1 :=
  fun j hj => (hz.1 j).mpr hj

theorem vanishing_outside (hz : reads z r) (j : Mark) (hj : ¬ selected r j) :
    z.2 j = 0 := by
  by_contra ne
  exact hj ((hz.2 j).mp ne)

theorem dependent (point : atBoundary h i m z) : dependence z.2 := by
  intro a
  have old : graphClosure h i m ≤ special h i m := le_sup_left
  have row : (∑ j : Mark, MvPolynomial.C (coefficient j a) * reciprocal j) ∈
      graphIdeal h i m := Ideal.subset_span (Or.inr (Or.inr (Or.inr ⟨a,rfl⟩)))
  have test := point.2.2 _ (old (in_closure row))
  rw [map_sum] at test
  calc
    _ = ∑ j : Mark, ev z (MvPolynomial.C (coefficient j a) * reciprocal j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, MvPolynomial.eval_C, rec_value, mul_comm]
    _ = 0 := test

theorem same_address (u : reads z r) (v : reads z r') : r = r' := by
  apply Prod.ext
  · apply Finset.ext
    intro j
    exact (u.1 (.inl j)).symm.trans (v.1 (.inl j))
  apply Finset.ext
  intro j
  exact (u.1 (.inr j)).symm.trans (v.1 (.inr j))

theorem same_pair (c : circuitPoint r)
    (one : atBoundary h i m z) (two : atBoundary h i m z')
    (u : reads z r) (v : reads z' r) : z = z' := by
  apply Prod.ext
  · obtain ⟨x, _, _, line⟩ := c.2.2.1
    obtain ⟨s, hs⟩ := line z.1 (vanishing u)
    obtain ⟨t, ht⟩ := line z'.1 (vanishing v)
    have eq : s = t :=
      inverse_unique ((hs i).symm.trans one.1) ((ht i).symm.trans two.1)
    funext j
    rw [hs, ht, eq]
  obtain ⟨y, _, _, _, line⟩ := c.2.2.2
  obtain ⟨s, hs⟩ := line z.2 (dependent one) (vanishing_outside u)
  obtain ⟨t, ht⟩ := line z'.2 (dependent two) (vanishing_outside v)
  have eq : s = t :=
    inverse_unique ((hs m).symm.trans one.2.1) ((ht m).symm.trans two.2.1)
  funext j
  rw [hs, ht, eq]

attribute [local irreducible] labels

theorem fixed_gauge (hr : r ∈ labels) (one : atBoundary h i m z) (u : reads z r) :
    ∃! s : Pair, atBoundary h i m s ∧ reads s r := by
  refine ⟨z, ⟨one,u⟩, ?_⟩
  rintro s ⟨two,v⟩
  simp only [labels, Finset.mem_filter] at hr
  exact same_pair hr.2 two one v u

theorem fixed_label (hr : r ∈ labels) (u : reads z r) :
    ∃! l : Mask, l ∈ labels ∧ reads z l := by
  refine ⟨r, ⟨hr,u⟩, ?_⟩
  exact fun _ t => same_address t.2 u

end
end RF.CyclicRootRoles.At22.Literal
