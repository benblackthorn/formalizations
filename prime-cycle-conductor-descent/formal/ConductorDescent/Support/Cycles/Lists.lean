module

public import ConductorDescent.Statements.CycleLists
public import ConductorDescent.Interval.TimePacking

/-!
# Passing between indexed cycles and their lengths

The list retains a phase for every cycle. Forgetting these phases keeps
lengths in the same order and preserves the multiplicities.
-/

public section

namespace ConductorDescent

open Boundary Interval.Time

variable {k : ℕ} {X : Multiset ℂ} {L : List CycleData} {c : CycleData}

theorem Decomposes.cons_iff :
    Decomposes k X (c :: L) ↔
      c.1.Prime ∧ c.1 ∣ k ∧ c.2 ∈ roots k ∧
        ∃ Y, X = cycleBag c.1 c.2 + Y ∧ Decomposes k Y L := by
  simp only [Decomposes,List.forall_mem_cons,List.map_cons,List.sum_cons]
  constructor
  · rintro ⟨⟨⟨hp,hd,ha⟩,tail⟩,eq⟩
    exact ⟨hp,hd,ha,_,eq,tail,rfl⟩
  rintro ⟨hp,hd,ha,Y,rfl,tail,rfl⟩
  exact ⟨⟨⟨hp,hd,ha⟩,tail⟩,rfl⟩

theorem Decomposes.packing (h : Decomposes k X L) : Packing k X (L.map Prod.fst) := by
  induction L generalizing X with
  | nil =>
    rw [h.2]
    exact .nil
  | cons c L ih =>
    obtain ⟨hp,hd,ha,Y,rfl,tail⟩ := cons_iff.mp h
    exact .cons hp hd ha (ih tail)

theorem Decomposes.cycles (h : Decomposes k X L) : Cycles k X := by
  have p := h.packing
  generalize L.map Prod.fst = R at p
  clear h
  induction p with
  | nil => exact .nil
  | cons hp hd ha _ ih => exact .cons _ _ hp hd ha ih

theorem Boundary.Cycles.decomposes (h : Cycles k X) : ∃ L, Decomposes k X L := by
  induction h with
  | nil => exact ⟨[],by simp [Decomposes]⟩
  | cons q a hp hd ha _ ih =>
    obtain ⟨L,tail⟩ := ih
    exact ⟨(q,a) :: L,Decomposes.cons_iff.mpr ⟨hp,hd,ha,_,rfl,tail⟩⟩

theorem Decomposes.part (h : Decomposes k X L) (hc : c ∈ L) : cycleBag c.1 c.2 ≤ X := by
  induction L generalizing X with
  | nil => simp at hc
  | cons d L ih =>
    obtain ⟨_,_,_,Y,rfl,tail⟩ := cons_iff.mp h
    rcases List.mem_cons.mp hc with rfl | rem
    · exact le_self_add
    exact (ih tail rem).trans le_add_self

end ConductorDescent
