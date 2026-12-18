module

public import ConductorDescent.SmallNorm.SeptEdges

/-!
# Coverage of the sparse lists

With at most two classes the sparse test uses no edge,
with three classes at most one, and with four at most two.
Check the index of each such matching in the short list.
Also identify the matchings with zero or one edge.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

open Finset

variable {d : Bool} {s : Verdict} {l m p u : ℕ}

private theorem list_check : ∀ m : Fin 5, ∀ i : Fin (routeCount m false),
    let l := route false i
    (support l).card ≤ m.val - 2 →
      indexShort i < shortCount m ∧ shortRoute (indexShort i) = l := by
  decide +kernel

private theorem few : ∀ i : Fin 1225, let l := route false i
    ((support l).card = 0 → l = 13 ^ 4 - 1) ∧
      ((support l).card = 1 → ∃ x y : Fin 6, support l = {x} ∧ l = single x y) := by
  decide +kernel

theorem few_edges (h : Found m l false) :
    ((support l).card = 0 → l = 13 ^ 4 - 1) ∧
      ((support l).card = 1 → ∃ x y : Fin 6, support l = {x} ∧ l = single x y) := by
  have bound : routeCount m false ≤ 1225 := by
    simp only [routeCount, Bool.false_eq_true, ↓reduceIte, freeCount]
    split_ifs <;> decide
  simpa only [h.2] using few ⟨_, h.1.trans_le bound⟩

/-- The matching is short, or it avoids the specified edge. -/
@[expose]
def Good (m l u : ℕ) : Prop :=
  if u = 0 then (support l).card ≤ m - 2 else carries u l = false

theorem permitted (test : permits s d m p u = true) (bound : m ≤ 4)
    (hit : Found m l false) (good : Good m l u) : compare s d m p l = true := by
  by_cases z : u = 0
  · subst u
    rw [permits, ite_eq_left rfl] at test
    have short := list_check ⟨m, by omega⟩ ⟨_, hit.1⟩
    dsimp only at short
    rw [hit.2] at short
    have both := short good
    have yes := allBefore_get test both.1
    rwa [both.2] at yes
  rw [permits, ite_eq_right z, Bool.and_eq_true] at test
  rw [Good, ite_eq_right z] at good
  have yes := allBefore_get test.2 hit.1
  simpa only [hit.2, good, Bool.false_or] using yes

theorem avoided (test : permits s d m p u = true) (ne : u ≠ 0) :
    u / 4 < m ∧ u % 4 < u / 4 := by
  simp only [permits, ite_eq_right ne, Bool.and_eq_true, decide_eq_true_eq] at test
  exact test.1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
