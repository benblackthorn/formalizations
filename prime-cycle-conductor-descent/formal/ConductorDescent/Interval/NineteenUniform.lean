module

public import ConductorDescent.Interval.NineteenSigns
public import ConductorDescent.Applications.NativeTests
import ConductorDescent.Interval.NineteenMoment
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Every admissible histogram is uniform

The two integer contrasts bound the squared length of every
linear combination. Four exceptional entries would violate
this bound, and fewer cannot balance.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {e f : G → Fin 5} {t s : G} {i j d : Fin 5}

private theorem vanishes {Y : G → ℤ} (h : Signed Y) (bound : Bounded Y) : ∀ t, Y t = 0 := by
  by_contra! some
  obtain ⟨a,b,P⟩ := h.four bound some
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let : IsCyclic G := isCyclic_of_prime_card (Nat.card_eq_fintype_card.trans h.size)
  let : CommGroup G := IsCyclic.commGroup
  exact P.impossible bound

theorem Histograms.flat_counts (h : Histograms e f) : FlatCounts e f 4 := by
  refine ⟨h.left,h.right,?_⟩
  intro t ne d
  exact h.flat (vanishes h.signed h.bounded) ne d

end ConductorDescent.Interval.Nineteen
