module

public import ConductorDescent.SmallNorm.TernaryRestrictions

/-!
# Available indices during a traversal

After k occurrences have been read, the mask has a set bit at
precisely the unused indices. Reading the next occurrence toggles
one bit. The symmetry restrictions keep that choice available for
a lexicographically first reading.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

variable {n r k : ℕ} {p : Equiv.Perm (Fin 11)}

/-- The set of unused occurrences after the first k sites. -/
@[expose]
def Remaining (p : Equiv.Perm (Fin 11)) (k r : ℕ) : Prop :=
  ∀ j, r.testBit (p j).val = decide (k ≤ j.val)

/-- Toggle the bit of the chosen occurrence. -/
@[expose]
def advance (r x : ℕ) := r ^^^ (2 ^ x)

/-- The two anchors have already been used. -/
@[expose]
def choices (m r : ℕ) : List ℕ :=
  [2, 3, 4, 5, 6, 7, 8, 9, 10].filter (allowed m r)

theorem initial (zero : p 0 = 0) (one : p 1 = 1) : Remaining p 2 2044 := by
  have bit : ∀ j : Fin 11, (2044 : ℕ).testBit j.val = decide (2 ≤ j.val) := by decide
  intro j
  rw [bit]
  have a : p j = 0 ↔ j = 0 := by rw [← zero, p.injective.eq_iff, zero]
  have b : p j = 1 ↔ j = 1 := by rw [← one, p.injective.eq_iff, one]
  exact decide_eq_decide.mpr (by omega)

theorem Remaining.step (state : Remaining p k r) (i : Fin 11) (eq : i.val = k) :
    Remaining p (k + 1) (advance r (p i).val) := by
  intro j
  rw [advance, Nat.testBit_xor, Nat.testBit_two_pow, state]
  by_cases same : i = j
  · subst j
    simp [eq]
  have ne : (p i).val ≠ (p j).val := fun h => same (p.injective (Fin.ext h))
  simp only [decide_eq_false ne, Bool.bne_false]
  exact decide_eq_decide.mpr (by omega)

theorem Remaining.mem (state : Remaining p k r) (hn : n < 60) (f : First n p)
    (zero : p 0 = 0) (one : p 1 = 1) (i : Fin 11) (eq : i.val = k) (bound : 2 ≤ k) :
    (p i).val ∈ choices (limits n) r := by
  have a : p i ≠ 0 := fun h => (show i ≠ 0 by omega) (p.injective (h.trans zero.symm))
  have b : p i ≠ 1 := fun h => (show i ≠ 1 by omega) (p.injective (h.trans one.symm))
  have listed : ∀ j : Fin 11, j ≠ 0 → j ≠ 1 → j.val ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10] := by
    decide
  refine List.mem_filter.mpr ⟨listed _ a b, ?_⟩
  refine allowed_of_rule f (restricted hn _) i rfl ?_ ?_ ?_
  · have h := state 0
    rw [zero] at h
    exact h.trans (decide_eq_false (by omega))
  · rw [state, eq, decide_eq_true le_rfl]
  intro j before
  rw [state, decide_eq_false (by omega)]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
