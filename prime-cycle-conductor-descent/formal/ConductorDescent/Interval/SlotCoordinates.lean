module

public import ConductorDescent.Interval.Slots
import ConductorDescent.Interval.Parameters

/-!
# Reading one site at each colour

Every unmarked slot contains a unique site of each colour. For fixed
source and target slots, a prescribed ratio therefore selects one
target colour for every source colour.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u v

open Finset
open scoped Classical

variable {p : ℕ} {J : Type v} {G : Type u}

namespace Slots

variable [Group G] (A : Slots p J G)

omit [Group G] in
private theorem present (i : J) (z : Phase p) : A.coord.symm (some i, z) ≠ none := by
  intro e
  have h := congrArg (fun x => (A.coord x).1) e
  simp [A.mark] at h

/-- The actual site of one colour in a full slot. -/
@[expose]
def place (i : J) (z : Phase p) : G := (A.coord.symm (some i, z)).getD 1

theorem at_place (i : J) (z : Phase p) : A.coord (some (A.place i z)) = (some i, z) := by
  suffices some (A.place i z) = A.coord.symm (some i, z) by rw [this, A.coord.apply_symm_apply]
  have h := A.present i z
  unfold place
  cases e : A.coord.symm (some i, z)
  · exact (h e).elim
  · rfl

theorem slot_place (i : J) (z : Phase p) : A.slot (A.place i z) = some i :=
  congrArg Prod.fst (A.at_place i z)

theorem letter_place (i : J) (z : Phase p) : A.letter (A.place i z) = z.val :=
  congrArg (fun a => a.2.val) (A.at_place i z)

theorem place_unique {x : G} {i : J} {z : Phase p}
    (s : A.slot x = some i) (e : A.letter x = z.val) : A.place i z = x := by
  apply Option.some.inj
  exact A.coord.injective ((A.at_place _ _).trans (Prod.ext s (Subtype.ext e)).symm)

end Slots

/-- The ratio to select for each ordered slot pair. -/
abbrev Ratios (p : ℕ) (J : Type v) := Option J → Option J → Phase p

/-- Reversing the pair reverses and inverts its target ratio. -/
@[expose]
noncomputable def backRatio (r : Ratios p J) : Ratios p J :=
  fun i j => invPhase (r j i)

theorem colour_one (hp : p ≠ 0) [Fintype (Phase p)] (z r : Phase p)
    (P : Prop) [Decidable P] :
    (∑ w : Phase p, if P ∧ z.val = r.val * w.val then (1 : ℕ) else 0) =
      if P then 1 else 0 := by
  let u : Phase p := ⟨z.val / r.val, root_div z.2 r.2⟩
  have eq (w : Phase p) : z.val = r.val * w.val ↔ w = u := by
    rw [Subtype.ext_iff]
    change _ ↔ w.val = z.val / r.val
    rw [eq_div_iff (letter_ne_zero hp r.2), mul_comm]
    exact eq_comm
  by_cases h : P
  · simp [h, eq]
  · simp [h]

end ConductorDescent.Interval
