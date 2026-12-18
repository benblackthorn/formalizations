module

public import ConductorDescent.Interval.GramAxes

/-!
# Recovering coefficients from coordinates

A vertex of degree less than two provides a free coordinate. Along
a diagram edge the coefficient difference is a coordinate up to
sign. Divisibility at every coordinate therefore propagates to
every vertex, by connectedness.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I]

omit [Fintype I] in
theorem coordinate_sub (f g : V I → ℤ) (q : Axis I) :
    coordinate (f - g) q = coordinate f q - coordinate g q := by
  cases q <;> simp [coordinate]
  omega

theorem coordinate_total (c : I → V I → ℤ) (q : Axis I) :
    coordinate (total c) q = ∑ i, coordinate (c i) q := by
  cases q <;> simp only [coordinate, total, Sum.elim_inl, Sum.elim_inr, sum_sub_distrib]

namespace Data

variable {A : Data I} {u : V I} {S : Finset (V I)}

private theorem free [Nonempty I] (s : A.Simple u S) :
    ∃ x ∈ S, (A.nbr S x).card < 2 := by
  by_contra! all
  have bad : A.B (mass S) (mass S) ≤ 0 := by
    rw [A.mass_pair]
    apply sum_nonpos
    intro x hx
    rw [A.symm, s.inside hx (Subset.refl _) hx]
    have := all x hx
    omega
  rw [s.tree] at bad
  omega

private theorem adjacent_dvd {d : ℤ} {f : V I → ℤ}
    (h : ∀ q ∈ A.axes S, d ∣ coordinate f q)
    {x y : V I} (hx : x ∈ S) (hy : y ∈ S) (edge : A.B x y = -1) : d ∣ f x - f y := by
  rcases trichotomous (r := WellOrderingRel) x y with l | e | r
  · exact h (.inl (x, y)) (inl_mem_disjSum.mpr (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, edge⟩, l⟩))
  · subst y; rw [sub_self]; exact dvd_zero _
  · have back : d ∣ f y - f x := h (.inl (y, x)) (inl_mem_disjSum.mpr (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy, hx⟩, (A.symm _ _).trans edge⟩, r⟩))
    rw [← neg_sub (f y) (f x)]
    exact dvd_neg.mpr back

theorem Simple.coordinate_divides [Nonempty I] (s : A.Simple u S)
    {d : ℤ} {f : V I → ℤ} (h : ∀ q ∈ A.axes S, d ∣ coordinate f q) :
    ∀ x ∈ S, d ∣ f x := by
  obtain ⟨x, hx, small⟩ := free s
  have first : d ∣ f x := h (.inr ⟨x, 0⟩) (inr_mem_disjSum.mpr
    (mem_sigma.mpr ⟨hx, mem_range.mpr (Nat.sub_pos_of_lt small)⟩))
  let T := S.filter fun y => d ∣ f y
  have sub : T ⊆ S := filter_subset _ _
  have ne : T.Nonempty := ⟨x, mem_filter.mpr ⟨hx, first⟩⟩
  intro y hy
  by_contra bad
  have diff : (S \ T).Nonempty :=
    ⟨y, mem_sdiff.mpr ⟨hy, fun m => bad (mem_filter.mp m).2⟩⟩
  have dis : Disjoint (S \ T) T := disjoint_left.mpr fun _ m => (mem_sdiff.mp m).2
  refine s.connected dis (sdiff_union_of_subset sub) diff ne ?_
  intro u hu v hv
  obtain ⟨us, ut⟩ := mem_sdiff.mp hu
  rcases s.edge us (sub hv) (fun e => ut (e.symm ▸ hv)) with zero | edge
  · exact zero
  have dv := (mem_filter.mp hv).2
  have du := (dvd_sub_left dv).mp (adjacent_dvd h us (sub hv) edge)
  exact (ut (mem_filter.mpr ⟨us, du⟩)).elim

end Data

end ConductorDescent.Interval.Gram
