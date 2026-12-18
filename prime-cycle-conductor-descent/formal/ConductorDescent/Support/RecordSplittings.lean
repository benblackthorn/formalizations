module

public import ConductorDescent.Statements.SlotRecords
import Mathlib.Logic.Equiv.Basic

/-!
# Recording splittings

Keep the original occurrences and interchange the label of the added
one with zero. No choice of a preferred ordering of equal phases is needed.
-/

public section

namespace ConductorDescent.Slot

universe u

variable {G : Type u} {h k r : ℕ}

theorem assign {I : Type u} {W : I → ℂ} (part : SplitsIntoCycles h r W) :
    ∃ c, Partition (h := h) r W c := by
  obtain ⟨a, u, e, he⟩ := part
  exact ⟨fun i => (e.symm i).1, a, u, e, fun i z =>
    ⟨congrArg Prod.fst (e.symm_apply_apply (i, z)), he i z⟩⟩

theorem assign_mark [NeZero h] {W : G → ℂ}
    (part : SplitsIntoCycles h r (completedRow W)) :
    ∃ c, c none = (0 : Fin h) ∧ Partition r (completedRow W) c := by
  obtain ⟨a, u, e, he⟩ := part
  let σ := Equiv.swap (e.symm none).1 (0 : Fin h)
  refine ⟨fun i => σ (e.symm i).1, Equiv.swap_apply_left _ _,
    a ∘ σ.symm, fun j => u _, (σ.symm.prodCongr (Equiv.refl _)).trans e, ?_⟩
  intro j z
  change σ (e.symm (e (σ.symm j, z))).1 = j ∧ _
  exact ⟨by rw [e.symm_apply_apply, σ.apply_symm_apply], he _ _⟩

variable [Group G] [NeZero h]

theorem record {P : OrderedRows G}
    (a : IsRow k P.1) (b : IsRow k P.2)
    (l : SplitsIntoCycles h r (completedRow P.1))
    (m : SplitsIntoCycles h r (completedRow P.2))
    (t : ∀ t : G, t ≠ 1 → SplitsIntoCycles (2 * h) r (correctedList P.1 P.2 t)) :
    ∃ (C : Book G h) (L : LagBook G h), Recorded k r P C ∧ RecordedLags r P L := by
  classical
  obtain ⟨u, hu⟩ := assign_mark l
  obtain ⟨v, hv⟩ := assign_mark m
  choose f hf using fun t' ht => assign (t t' ht)
  refine ⟨fun j => if j then v else u, fun j => if h : j ≠ 1 then f j h else fun _ => 0,
    ?_, fun j hj => ?_⟩
  · rintro (_ | _)
    · exact ⟨a, hu⟩
    exact ⟨b, hv⟩
  simpa only [dite_eq_left hj] using hf j hj

end ConductorDescent.Slot
