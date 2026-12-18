module

public import ConductorDescent.SmallNorm.NineteenRows
import ConductorDescent.SmallNorm.NineteenFives
import ConductorDescent.SmallNorm.NineteenPunctures
import ConductorDescent.SmallNorm.SingleTail
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Excluding a zero row sum at nineteen sites for least prime five

The three possible inventories of the companion are excluded
by the time-moment tests. The group is automatically cyclic,
so no commutativity assumption is needed in the conclusion.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {G : Type u} [Fintype G] {k : ℕ} {A B : G → ℂ}

private theorem exclude_nineteen [CommGroup G] (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G = 19) (pair : (A, B) ∈ legendrePairs k G)
    (l : Three k 5 7 7 (rowBag A)) {S : Finset (Fin 7)}
    (part : SeventhPart S) (r : NineteenCompanion k S (rowBag B)) : False := by
  rcases r with ⟨three, _, tail, eq⟩ | ⟨four, _, tail, eq⟩ | ⟨four, _, hb, eq⟩
  · exact exclude_eleven_at_nineteen ho least size pair l three tail eq
  · obtain ⟨F⟩ := (four_frame part four).1
    exact exclude_three_fives ho least size pair l F four tail eq
  exact exclude_punctured_nineteen ho least size pair l (four_frame part four).2 hb eq

/-- Neither row can vanish at nineteen sites. -/
theorem five_at_19 [Group G] (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G = 19) (pair : (A, B) ∈ legendrePairs k G) :
    rowSum A ≠ 0 := by
  intro zero
  obtain ⟨l, _, ha, _, part, form⟩ := nineteen_rows ho least size pair zero
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let : IsCyclic G := isCyclic_of_prime_card (Nat.card_eq_fintype_card.trans size)
  let : CommGroup G := IsCyclic.commGroup
  exact exclude_nineteen ho least size (phase_second ho.pos pair ha) l part form

end ConductorDescent.SmallNorm
