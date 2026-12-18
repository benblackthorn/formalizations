module

public import ConductorDescent.Interval.LabelsAlign
import ConductorDescent.Interval.NineQuotients
import ConductorDescent.Interval.SlotTests

/-!
# A single marked incidence at order twenty-seven

The first moment would send a whole seven-slot into a
three-element fibre of the abelian quotient.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset
open scoped Classical

open Labels

variable {k j : ℕ} {G : Type u} [Group G] [Fintype G]
  {W V : G → ℂ} {A : Marked k 7 (Fin 3) W} {B : Marked k 7 (Fin 3) V}

theorem no_lone (n : Fintype.card G = 27) (l : IsRow k W) (r : IsRow k V)
    (cyc : ∀ t : G, t ≠ 1 → SplitsIntoCycles j 7 (correctedList W V t)) (i : Fin 3) :
    ¬ LoneMark A.code B.code i := by
  intro one
  obtain ⟨Q, _, _, π, onto, size⟩ := quotient n
  obtain ⟨y, eq⟩ := Slots.aligned_population (A := A.slots) (i := i) π (by decide)
    (aligned A B π (by decide) l r cyc one)
  have bound := population_mono π (subset_univ (A.slots.sites (some i))) y
  rw [population_equal onto y, eq] at bound
  have order := card_quotient onto
  rw [Fintype.card_multiplicative, size] at order
  omega

end ConductorDescent.Interval.Nine
