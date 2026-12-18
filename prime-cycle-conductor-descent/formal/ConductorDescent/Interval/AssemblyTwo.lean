module

public import ConductorDescent.Statements.PhaseFibre
import ConductorDescent.Interval.AssemblyBags
import ConductorDescent.Boundary.Descent
import Mathlib.Algebra.Group.TypeTags.Finite
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Test

/-!
# Two cycles of any common prime length

The descent argument for two cycles uses the least prime only when
producing the partitions. Given the partitions, it applies to every
odd prime length dividing the alphabet.
-/

public section

namespace ConductorDescent.Interval.Assembly

universe u v

open Boundary Finset
open scoped Classical

variable {k r : ℕ} {I G : Type u} [Fintype I] [Group G] [Fintype G]

private theorem two {W : I → ℂ} (rp : r.Prime) (row : IsRow k W) (neg : rowSum W = -1)
    (split : SplitsIntoCycles 2 r (completedRow W)) :
    TwoCycles k r (1 ::ₘ rowBag W) := by
  obtain ⟨c, inside, eq⟩ := bag rp.pos (completed_zero row neg).1 split
  rw [completed, Fin.sum_univ_two] at eq
  exact ⟨_, _, inside _, inside _, eq⟩

private theorem four {W : I → ℂ} (rp : r.Prime) (row : IsRow k W)
    (split : SplitsIntoCycles 4 r W) : FourCycles k r (rowBag W) := by
  obtain ⟨c, inside, eq⟩ := bag rp.pos row split
  rw [Fin.sum_univ_succ, Fin.sum_univ_three] at eq
  exact ⟨_, _, ⟨_, _, inside 0, inside 1, rfl⟩, ⟨_, _, inside 2, inside 3, rfl⟩,
    eq.trans (by simp [add_assoc])⟩

theorem two_descent (ko : Odd k) (rp : r.Prime) (rd : r ∣ k)
    (n : Fintype.card G = 2 * r - 1) (ft : FeitThompson G) {P : (G → ℂ) × (G → ℂ)}
    (pair : P ∈ normalizedPairs k G) (l : SplitsIntoCycles 2 r (completedRow P.1))
    (s : SplitsIntoCycles 2 r (completedRow P.2))
    (cyc : ∀ t : G, t ≠ 1 → SplitsIntoCycles 4 r (correctedList P.1 P.2 t)) :
    P ∈ normalizedPairs r G := by
  have low := rp.two_le
  have odd : Odd (Fintype.card G) := ⟨r - 1, by omega⟩
  have : Group.IsSolvable G := ft odd
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have proper := (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  have : Nontrivial (Group.Abelianization G) := QuotientGroup.nontrivial_iff.mpr proper
  have onto : Function.Surjective (Group.Abelianization.of : G →* Group.Abelianization G) :=
    QuotientGroup.mk'_surjective (commutator G)
  have : Finite (Group.Abelianization G) := Finite.of_surjective _ onto
  let : Fintype (Group.Abelianization G) := Fintype.ofFinite _
  have bags (t : G) (ht : t ≠ 1) :
      FourCycles k r (products t P.1 + products t P.2 + {1, 1}) := by
    rw [← corrected]
    exact four rp (corrected_row pair.1.1 pair.1.2.1 t) (cyc t ht)
  obtain ⟨a, b⟩ := descent_from_cycles (Q := Additive (Group.Abelianization G))
    ko rd rp n Group.Abelianization.of onto pair.1.1 pair.1.2.1 pair.2.1 pair.2.2
    (two rp pair.1.1 pair.2.1 l) (two rp pair.1.2.1 pair.2.2 s) bags
  exact ⟨⟨a, b, pair.1.2.2⟩, pair.2⟩

end ConductorDescent.Interval.Assembly
