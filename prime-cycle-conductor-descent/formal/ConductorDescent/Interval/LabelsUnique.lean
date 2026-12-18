module

public import ConductorDescent.Interval.LabelsAlign
public import ConductorDescent.Interval.LabelsFibre
import ConductorDescent.Interval.AtomOrders
import ConductorDescent.Interval.SlotTests
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# The test for a unique marked occurrence

At the three small time orders use the entire time group for the
moment argument. At any larger order with distinct labels, use an
abelian quotient and the within-slot count.
-/

public section

namespace ConductorDescent.Interval.Labels

universe u v

open Boundary Finset
open scoped Classical

variable {k p j : ℕ} {G : Type u} [Group G] [Fintype G]
  {W V : G → ℂ} {A : Marked k p (Fin 3) W} {B : Marked k p (Fin 3) V}

theorem no_lone (pp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G = 4 * p - 1)
    (ft : FeitThompson G) (test : p ≤ 17 ∨ Distinct A ∧ Distinct B)
    (l : IsRow k W) (r : IsRow k V)
    (cyc : ∀ t : G, t ≠ 1 → SplitsIntoCycles j p (correctedList W V t)) (i : Fin 3) :
    ¬ LoneMark A.code B.code i := by
  intro one
  rcases test with small | both
  · let : CommGroup G := { ‹Group G› with mul_comm := Atom.commutative pp lo small n }
    let π : G →* Multiplicative (Additive G) := MonoidHom.id G
    have inj : Function.Injective π := fun _ _ e => e
    have same := aligned A B π pp.pos l r cyc one
    obtain ⟨z, different⟩ : ∃ z : Phase p, z.val ≠ 1 := by
      have prim := root_primitive _ pp.ne_zero
      exact ⟨⟨_, prim.pow_eq_one⟩, prim.ne_one pp.one_lt⟩
    have eq := inj (same z ⟨1, one_pow p⟩)
    apply different
    exact (A.slots.letter_place i z).symm.trans
      ((congrArg A.slots.letter eq).trans (A.slots.letter_place i ⟨1, one_pow p⟩))
  obtain ⟨Q, _, _, _, π, onto⟩ := abelian_projection pp.two_le n ft
  obtain ⟨y, eq⟩ := Slots.aligned_population (A := A.slots) (i := i) π pp.pos
    (aligned A B π pp.pos l r cyc one)
  exact no_full π lo n both.1 both.2 l r cyc onto i y eq

end ConductorDescent.Interval.Labels
