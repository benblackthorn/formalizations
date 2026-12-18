module

public import ConductorDescent.Further.AtFortyFour.Lifts.Grid

/-!
# Selecting rows of the grid

The list may retain more rows than necessary. A coverage check ensures
that it contains every possible solution.
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift.Grid

open Pack

/-- The bit set of the listed row indices. -/
@[expose]
def marks : List ℕ → ℕ
  | [] => 0
  | i::xs => (1 <<< i) ||| marks xs

theorem mem_of_mark {i : ℕ} {xs : List ℕ} (h : (marks xs).testBit i = true) : i ∈ xs := by
  induction xs with
  | nil => simp [marks] at h
  | cons j xs ih =>
    rw [marks, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with a | b
    · have : j = i := by simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm] using a
      simp [this]
    exact List.mem_cons_of_mem _ (ih b)

/-- Copy the indicated bits in list order, starting at the least significant bit. -/
@[expose]
def gather (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::xs => (if x.testBit i then 1 else 0) ||| (gather x xs <<< 1)

private theorem head_bit (x i : ℕ) (xs : List ℕ) :
    (gather x (i::xs)).testBit 0 = x.testBit i := by
  rw [gather, Nat.testBit_or, Nat.testBit_shiftLeft]
  cases x.testBit i <;> rfl

private theorem tail_bit (x i j : ℕ) (xs : List ℕ) :
    (gather x (i::xs)).testBit (j+1) = (gather x xs).testBit j := by
  rw [gather, Nat.testBit_or, Nat.testBit_shiftLeft]
  simp only [Nat.add_sub_cancel, Nat.succ_le_succ_iff, Nat.zero_le, decide_true, Bool.true_and]
  have e : Nat.testBit 1 (j+1) = false := by simpa using @Nat.testBit_two_pow 0 (j+1)
  cases x.testBit i <;> simp [e]

theorem located {i : ℕ} {xs : List ℕ} (h : i ∈ xs) :
    ∃ j < xs.length, ∀ x, (gather x xs).testBit j = x.testBit i := by
  induction xs with
  | nil => simp at h
  | cons v vs ih =>
    rcases List.mem_cons.mp h with rfl|ht
    · exact ⟨0, by simp, fun x => head_bit x _ _⟩
    obtain ⟨j,hj,eq⟩ := ih ht
    exact ⟨j+1, Nat.succ_lt_succ hj, fun x => (tail_bit x _ _ _).trans (eq x)⟩

/-- Select the listed grid rows in order, retaining the assigned coordinates. -/
@[expose]
def keep (g : Grid) (xs : List ℕ) : Grid :=
  ⟨xs.length,g.count,fun j => ⟨gather (g.col j).pos xs, gather (g.col j).neg xs⟩⟩

theorem keep_holds {g : Grid} {v : ℕ → ZMod 3} {i : ℕ} (h : g.holds v i)
    {xs : List ℕ} (hit : (marks xs).testBit i = true) : ∃ j, (g.keep xs).holds v j := by
  obtain ⟨j,hj,e⟩ := located (mem_of_mark hit)
  refine ⟨j,hj,fun a ha => ?_⟩
  simp only [keep, Pack.read, e]
  exact h.2 _ ha

end Lift.Grid

end ConductorDescent.FortyFour
