module

public import ConductorDescent.Interval.GramTree

/-!
# There is at most one branch vertex

If two vertices had three neighbours each, take a shortest connected
part containing them, using norm two for connectedness. Every other
vertex of that part has at least two neighbours there, since deleting
a leaf would preserve norm two. The sum then pairs with the entire
diagram to at most minus two.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I]

namespace Data

variable {A : Data I} {u : V I} {S T : Finset (V I)} {x y : V I}

theorem Simple.erase_two (s : A.Simple u S) (sub : T ⊆ S)
    (two : A.B (mass T) (mass T) = 2) (hx : x ∈ T)
    (ne : (T.erase x).Nonempty) (leaf : (A.nbr T x).card ≤ 1) :
    A.B (mass (T.erase x)) (mass (T.erase x)) = 2 := by
  have low := s.lower ((erase_subset _ _).trans sub) ne
  have eq : mass (T.erase x) = mass T - x := by
    rw [eq_sub_iff_add_eq]
    exact sum_erase_add _ _ hx
  have edge := s.inside (sub hx) sub hx
  have replace : A.B (mass (T.erase x)) (mass (T.erase x)) =
      2 + 2 - 2 * A.B x (mass T) := by
    rw [eq, A.norm_sub, two, s.norm (sub hx), A.symm]
  omega

private theorem two_leaves (s : A.Simple u S) (sub : T ⊆ S)
    (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y)
    (dx : (A.nbr S x).card = 3) (dy : (A.nbr S y).card = 3)
    (many : ∀ z ∈ T, z ≠ x → z ≠ y → 2 ≤ (A.nbr S z).card) :
    A.B (mass S) (mass T) ≤ -2 := by
  have ax : A.B (mass S) x = -1 := by
    rw [A.symm, s.inside (sub hx) (Subset.refl _) (sub hx), dx]; decide
  have ay : A.B (mass S) y = -1 := by
    rw [A.symm, s.inside (sub hy) (Subset.refl _) (sub hy), dy]; decide
  have bound : (∑ z ∈ (T.erase x).erase y, A.B (mass S) z) ≤ 0 := by
    refine sum_nonpos fun z hz => ?_
    obtain ⟨ny, mem⟩ := mem_erase.mp hz
    obtain ⟨nx, zt⟩ := mem_erase.mp mem
    have deg := many z zt nx ny
    rw [A.symm, s.inside (sub zt) (Subset.refl _) (sub zt)]
    omega
  rw [A.mass_pair, ← add_sum_erase _ _ hx,
    ← add_sum_erase _ _ (show y ∈ T.erase x from mem_erase.mpr ⟨ne.symm, hy⟩), ax, ay]
  omega

/-- All other vertices have degree at most two once one vertex
is known to have three neighbours. -/
theorem Simple.one_branch [Nonempty I] (s : A.Simple u S) (hx : x ∈ S)
    (dx : (A.nbr S x).card = 3) (hy : y ∈ S) (ne : x ≠ y) : (A.nbr S y).card ≤ 2 := by
  by_contra! bad
  have dy : (A.nbr S y).card = 3 := by have := s.degree_le hy; omega
  let good := fun T : Finset (V I) => x ∈ T ∧ y ∈ T ∧ A.B (mass T) (mass T) = 2
  have seed : (S.powerset.filter good).Nonempty :=
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hx, hy, s.tree⟩⟩
  obtain ⟨T, hT, low⟩ := exists_min_image _ Finset.card seed
  obtain ⟨pow, xt, yt, two⟩ := mem_filter.mp hT
  have sub := mem_powerset.mp pow
  have many (z) (hz : z ∈ T) (nx : z ≠ x) (ny : z ≠ y) : 2 ≤ (A.nbr S z).card := by
    by_contra! small
    have a : x ∈ T.erase z := mem_erase.mpr ⟨nx.symm, xt⟩
    have b : y ∈ T.erase z := mem_erase.mpr ⟨ny.symm, yt⟩
    have bound := card_le_card (A.nbr_mono sub z)
    have delete := s.erase_two sub two hz ⟨x, a⟩ (by omega)
    have h := low (T.erase z) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sub), a, b, delete⟩)
    exact (card_erase_lt_of_mem hz).not_ge h
  have lower := A.pair_bound s.tree two (s.mass_positive (Subset.refl _) s.nonempty)
    (s.mass_positive sub ⟨x, xt⟩)
  have upper := two_leaves s sub xt yt ne dx dy many
  omega

end Data

end ConductorDescent.Interval.Gram
