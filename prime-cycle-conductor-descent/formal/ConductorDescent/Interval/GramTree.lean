module

public import ConductorDescent.Interval.GramNeighbors

/-!
# Components have total root norm two

Start at one simple root and enlarge a norm-two subset. Any edge
from the subset to another vertex allows that vertex to be added.
In the full connected diagram this reaches every generator.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I]

namespace Data

variable {A : Data I} {u : V I} {S T U : Finset (V I)} {x : V I}

theorem Simple.nonempty [Nonempty I] (s : A.Simple u S) : S.Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨f, h⟩ := A.coefficients s.1.2
  by_contra! empty
  have eq := A.aligned (h i) (h i)
  rw [A.diag, combine, empty, sum_empty, map_zero] at eq
  omega

/-- A nonempty induced subdiagram has a component of norm two. -/
theorem Simple.component (s : A.Simple u S) (sub : U ⊆ S) (ne : U.Nonempty) :
    ∃ T ⊆ U, T.Nonempty ∧ A.B (mass T) (mass T) = 2 ∧
      ∀ x ∈ U, x ∉ T → ∀ y ∈ T, A.B x y = 0 := by
  let good := fun T => T.Nonempty ∧ A.B (mass T) (mass T) = 2
  have seed : (U.powerset.filter good).Nonempty := by
    obtain ⟨x, hx⟩ := ne
    refine ⟨{x}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
      singleton_nonempty _, ?_⟩⟩
    simpa only [mass, sum_singleton] using s.norm (sub hx)
  obtain ⟨T, hT, high⟩ := exists_max_image _ Finset.card seed
  obtain ⟨pow, nt, two⟩ := mem_filter.mp hT
  have inc := mem_powerset.mp pow
  refine ⟨T, inc, nt, two, fun x hx out y hy => ?_⟩
  have hs := sub hx
  have diff : x ≠ y := fun h => out (h.symm ▸ hy)
  rcases s.edge hs (sub (inc hy)) diff with h | edge
  · exact h
  have hit : 0 < (A.nbr T x).card := card_pos.mpr ⟨y, mem_nbr.mpr ⟨hy, edge⟩⟩
  have larger : insert x T ⊆ U := insert_subset hx inc
  have lower := s.lower (larger.trans sub) (insert_nonempty _ _)
  have more : A.B (mass (insert x T)) (mass (insert x T)) =
      2 + 2 + 2 * (-(A.nbr T x).card : ℤ) := by
    rw [mass_insert out, A.norm_add, s.norm hs, two, s.outside hs (inc.trans sub) out]
  have h := high (insert x T) (mem_filter.mpr ⟨mem_powerset.mpr larger,
    insert_nonempty _ _, by omega⟩)
  rw [card_insert_of_notMem out] at h
  omega

theorem Simple.tree [Nonempty I] (s : A.Simple u S) : A.B (mass S) (mass S) = 2 := by
  obtain ⟨T, st, nt, two, closed⟩ := s.component (Subset.refl _) s.nonempty
  by_cases h : S ⊆ T
  · exact st.antisymm h ▸ two
  have ne := sdiff_nonempty.mpr h
  have dis : Disjoint (S \ T) T := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  exact (s.connected dis (sdiff_union_of_subset st) ne nt
    (fun x hx => closed x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)).elim

/-- Products of two positive roots are bounded below by minus one. -/
theorem pair_bound (A : Data I) {x y : V I} (nx : A.B x x = 2) (ny : A.B y y = 2)
    (px : 0 < A.B u x) (py : 0 < A.B u y) : -1 ≤ A.B x y := by
  by_contra! bad
  have bound := (A.bounds nx ny).1
  have rad := A.radical (x := x + y) (by rw [A.norm_add, nx, ny]; omega)
  have zero : A.B u (x + y) = 0 := by rw [A.symm, rad, LinearMap.zero_apply]
  rw [map_add] at zero
  omega

theorem Simple.degree_le [Nonempty I] (s : A.Simple u S) (hx : x ∈ S) :
    (A.nbr S x).card ≤ 3 := by
  have h := A.pair_bound (s.norm hx) s.tree (s.above hx)
    (s.mass_positive (Subset.refl S) s.nonempty)
  rw [s.inside hx (Subset.refl S) hx] at h
  omega

end Data

end ConductorDescent.Interval.Gram
