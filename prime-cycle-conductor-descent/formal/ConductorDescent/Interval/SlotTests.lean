module

public import ConductorDescent.Interval.LoneMark
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Abelian projection and interchange of the rows
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u v

open Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Group G] [Fintype G] {P : OrderedRows G}
  {U : SiteHeights G}

/-- A solvable group of order 4p − 1 has a quotient suitable for
the first-moment test. -/
theorem abelian_projection (lo : 2 ≤ p) (n : Fintype.card G = 4 * p - 1)
    (ft : FeitThompson G) :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Fintype Q) (_ : Nontrivial Q)
      (π : G →* Multiplicative Q), Function.Surjective π := by
  have odd : Odd (Fintype.card G) := ⟨2 * p - 1, by omega⟩
  have : Group.IsSolvable G := ft odd
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have proper := (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  have : Nontrivial (Group.Abelianization G) := QuotientGroup.nontrivial_iff.mpr proper
  have onto : Function.Surjective (Group.Abelianization.of : G →* Group.Abelianization G) :=
    QuotientGroup.mk'_surjective (commutator G)
  have : Finite (Group.Abelianization G) := Finite.of_surjective _ onto
  exact ⟨Additive (Group.Abelianization G), inferInstance, Fintype.ofFinite _, inferInstance,
    Group.Abelianization.of, onto⟩

omit [Fintype G] in
theorem population_mono {H : Type v} [Group H] (π : G →* H)
    {S T : Finset G} (sub : S ⊆ T) (y : H) :
    population π S y ≤ population π T y := card_le_card (filter_subset_filter _ sub)

theorem swap_preserves (pres : PreservesPooledLags P U) :
    PreservesPooledLags P.swap U.swap :=
  fun z hz t => (add_comm _ _).trans ((pres z hz t).trans (add_comm _ _))

end ConductorDescent.Interval
