module

public import ConductorDescent.Interval.PentadCheck
public import ConductorDescent.Interval.PentadNecessary
import ConductorDescent.Interval.PentadCase0
import ConductorDescent.Interval.PentadCase1
import ConductorDescent.Interval.PentadCase2
import ConductorDescent.Interval.PentadCase3
import ConductorDescent.Interval.PentadCase4
import ConductorDescent.Interval.PentadCase5
import ConductorDescent.Interval.PentadCase6

/-!
# The exceptional bisections

The only surviving pairs lack label zero and have no agreements
across the two halves.
-/

public section

namespace ConductorDescent.Interval.Pentad

open Finset Digits

universe u

theorem done {r : Row} (h : r ∈ firsts) : Done r := by
  simp only [firsts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  exact checked6

variable {G : Type u} [Group G] [Fintype G] {A B : G → Fin 5} {π : G →* Two}

theorem exceptional_of_pass (h : Halves π) (n : Fintype.card G = 18)
    (rule : Rule A B) (test : pass (pack π A) (pack π B) = true) :
    exceptional (pack π A) (pack π B) = true := by
  have empty : ([] : List Cover).all verified = true := rfl
  simp only [pass,congruent_ok h rule n,check_ok h n rule empty,
    check_ok h n rule covers_verified,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    List.any_eq_true] at test
  rcases test with e | ⟨c,_,bad⟩
  · exact e
  simp [no_charge h n rule c] at bad

/-- No zero label, and no agreements at any external lag. -/
@[expose]
def Forced (π : G →* Two) (A B : G → Fin 5) : Prop :=
  (inventory A).get 0 = 0 ∧ (inventory B).get 0 = 0 ∧
    ∀ t ∈ Even.lifts π other, (columnRow A B t).get 0 = 0

theorem forced_of_pass (h : Halves π) (n : Fintype.card G = 18) (rule : Rule A B)
    (p : pass (pack π A) (pack π B) = true) : Forced π A B := by
  have e := exceptional_of_pass h n rule p
  simp only [exceptional,Bool.and_eq_true,beq_iff_eq] at e
  obtain ⟨low,away⟩ := e
  have eq : (inventory A).get 0 + (inventory B).get 0 = 0 := by
    rw [← pack_total π,← pack_total π B,Row.get_plus,Row.get_plus,← add_assoc]
    exact low
  refine ⟨(Nat.add_eq_zero_iff.mp eq).1,(Nat.add_eq_zero_iff.mp eq).2,?_⟩
  have z : (total (pack π A) (pack π B) true).get 0 = 0 := away
  rw [total_get n] at z
  exact sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp z

end ConductorDescent.Interval.Pentad
