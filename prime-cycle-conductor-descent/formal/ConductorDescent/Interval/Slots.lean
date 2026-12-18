module

public import ConductorDescent.Statements.HeightData
public import ConductorDescent.Boundary.Roots
import ConductorDescent.Interval.Normalization

/-!
# A partition by marked slots and colours

The missing site has slot none and colour one. All other combinations
of a slot and a colour occur exactly once among the actual sites.
No quotient or height is implicit in this data.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u v

open Finset
open scoped Classical

/-- Coordinates on a completed row. The entry indexed by none is the
added occurrence in the marked cycle. -/
structure Slots (p : ℕ) (J : Type v) (G : Type u) where
  /-- A bijection between completed occurrences and (slot, colour) pairs. -/
  coord : Option G ≃ (Option J × Phase p)
  mark : (coord none).1 = none
  white : (coord none).2.val = 1

namespace Slots

variable {p : ℕ} {J : Type v} {G : Type u} (A : Slots p J G)

/-- The slot carrying an actual occurrence. -/
@[expose]
def slot (x : G) : Option J := (A.coord (some x)).1

/-- Its colour before any rephasing. -/
@[expose]
def letter (x : G) : ℂ := (A.coord (some x)).2.val

/-- Move all the sites of each slot together, keeping the marked slot fixed. -/
@[expose]
def lift (a : J → ℤ) (x : G) : ℤ := (A.slot x).elim 0 a

theorem alphabet : IsRow p A.letter := fun x => (A.coord (some x)).2.property

theorem colour_eq (x : Option G) : completedRow A.letter x = (A.coord x).2.val := by
  cases x
  · exact A.white.symm
  · rfl

theorem height_eq (a : J → ℤ) (x : Option G) :
    x.elim 0 (A.lift a) = (A.coord x).1.elim 0 a := by
  cases x
  · rw [A.mark]; rfl
  · rfl

theorem lifting (A : Slots p (Fin 3) G) (a : Fin 3 → ℤ) :
    CycleHeights p A.letter (A.lift a) a := by
  refine ⟨A.coord.symm, A.mark, fun i z => ?_⟩
  rw [A.colour_eq, A.height_eq, A.coord.apply_symm_apply]
  exact ⟨rfl, rfl⟩

/-- Recover the actual slot assignment from a height witness. -/
theorem of_heights {W : G → ℂ} {u : G → ℤ} {a : Fin 3 → ℤ}
    (h : CycleHeights p W u a) :
    ∃ A : Slots p (Fin 3) G, A.letter = W ∧ A.lift a = u := by
  obtain ⟨e, hm, he⟩ := h
  have data (x : Option G) : completedRow W x = (e.symm x).2.val ∧
      x.elim 0 u = (e.symm x).1.elim 0 a := by
    simpa only [Prod.mk.eta, e.apply_symm_apply] using he (e.symm x).1 (e.symm x).2
  exact ⟨⟨e.symm, hm, (data none).1.symm⟩,
    funext fun x => (data (some x)).1.symm, funext fun x => (data (some x)).2.symm⟩

variable [Fintype G]

/-- The actual support of a slot, omitting the single added occurrence. -/
@[expose]
noncomputable def sites (i : Option J) : Finset G := univ.filter fun x => A.slot x = i

theorem mem_sites {x : G} {i : Option J} : x ∈ A.sites i ↔ A.slot x = i := by
  simp [sites]

theorem card_sites (pos : 0 < p) (i : Option J) :
    (A.sites i).card + (if i = none then 1 else 0) = p := by
  let : Fintype (Phase p) := (Set.finite_of_encard_eq_coe (encard_roots pos)).fintype
  have size : Fintype.card (Phase p) = p := by
    have card := encard_roots pos
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at card
    exact Nat.cast_injective card
  let incl (z : Phase p) := A.coord.symm (i, z)
  have eq : (univ.image incl) = univ.filter (fun x => (A.coord x).1 = i) := by
    ext x
    constructor
    · rintro h
      obtain ⟨z, _, rfl⟩ := mem_image.mp h
      simp [incl]
    · intro h
      have first := (mem_filter.mp h).2
      exact mem_image.mpr ⟨(A.coord x).2, mem_univ _, by simp [incl, ← first]⟩
  have inj : Function.Injective incl :=
    fun _ _ h => congrArg Prod.snd (A.coord.symm.injective h)
  have card := congrArg Finset.card eq
  rw [card_image_of_injective _ inj, card_univ, size, card_filter, Fintype.sum_option,
    A.mark] at card
  rw [sites, card_filter, Nat.add_comm]
  simpa only [eq_comm, slot] using card.symm

end Slots

end ConductorDescent.Interval
