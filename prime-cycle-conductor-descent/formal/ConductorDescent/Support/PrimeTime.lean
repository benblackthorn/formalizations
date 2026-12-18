module

public import ConductorDescent.Statements.TwoConsequences
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Simple
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# A prime quotient of the time group
-/

public section

namespace ConductorDescent

universe u

theorem prime_time_quotient :
  ∀ (G : Type u) [Group G] [Fintype G], 1 < Fintype.card G → Odd (Fintype.card G) →
    FeitThompson G → ∃ ℓ : ℕ, ℓ.Prime ∧
      ∃ π : G →* Multiplicative (ZMod ℓ), Function.Surjective π := by
  intro G gr en n odd ft
  have : Group.IsSolvable G := ft odd
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp n
  have proper := (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  have : Nontrivial (Group.Abelianization G) := QuotientGroup.nontrivial_iff.mpr proper
  have onto : Function.Surjective (Group.Abelianization.of : G →* Group.Abelianization G) :=
    QuotientGroup.mk'_surjective (commutator G)
  have : Finite (Group.Abelianization G) := Finite.of_surjective _ onto
  have : Finite (Subgroup (Group.Abelianization G)) :=
    Finite.of_injective (fun M => (M : Set (Group.Abelianization G))) SetLike.coe_injective
  obtain ⟨M, hm⟩ := IsCoatomic.exists_coatom (Subgroup (Group.Abelianization G))
  have : IsSimpleGroup (Group.Abelianization G ⧸ M) :=
    CommGroup.isSimpleGroup_iff_isCoatom.mpr hm
  obtain ⟨q, p, ⟨e⟩⟩ :=
    exists_prime_addEquiv_ZMod (G := Group.Abelianization G ⧸ M)
  let π := (QuotientGroup.mk' M).comp (Group.Abelianization.of : G →* Group.Abelianization G)
  have sur : Function.Surjective π := (QuotientGroup.mk'_surjective M).comp onto
  exact ⟨q, p, e.toMultiplicative.toMonoidHom.comp π, e.toMultiplicative.surjective.comp sur⟩

theorem prime_time_quotient_statement : PrimeTimeQuotient.{u} := prime_time_quotient

end ConductorDescent
