module

public import ConductorDescent.Interval.DigitsRows

/-!
# Seventeen grade shapes and the trivial pair

Each triple lists the three slots after removing the marked
zero slot. The shape records only grade counts. Negating a
triple here is not a transformation of right lags.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

/-- The three slot grades besides the mark. -/
abbrev Triple := Fin 7 × Fin 7 × Fin 7

/-- One triple per row. -/
abbrev Shape := Triple × Triple

/-- Representatives including the constant pair. -/
@[expose]
def shapes : List Shape :=
  [((0,0,0), (0,0,0)), ((0,1,1), (0,1,1)), ((0,1,1), (1,1,1)),
   ((0,1,3), (1,3,6)), ((0,1,6), (1,1,6)), ((1,1,3), (1,3,6)),
   ((1,1,3), (2,3,5)), ((1,1,4), (2,3,5)), ((1,1,5), (1,2,5)),
   ((1,1,5), (1,2,6)), ((1,1,5), (2,3,4)), ((1,1,6), (1,3,4)),
   ((1,2,3), (1,2,4)), ((1,2,3), (1,3,5)), ((1,2,4), (1,2,4)),
   ((1,2,5), (1,2,5)), ((1,2,5), (1,2,6)), ((1,2,5), (1,3,4))]

/-- Multiplicities after scaling all slot grades by the indicated factor. -/
@[expose]
def counts (p : Triple) (u i : Fin 7) : ℕ :=
  (if i = 0 then 1 else 0) + (if i = u * p.1 then 1 else 0) +
  (if i = u * p.2.1 then 1 else 0) + (if i = u * p.2.2 then 1 else 0)

/-- Both grade counts, with row exchange and the two permitted signs. -/
@[expose]
def Matches (m r : Fin 7 → ℕ) (p : Shape) : Prop :=
  ∃ u v : Fin 7, u ≠ 0 ∧ (v = u ∨ v = -u) ∧
    ((m = counts p.1 u ∧ r = counts p.2 v) ∨
     (r = counts p.1 u ∧ m = counts p.2 v))

/-- Base-five encoding of a multiplicity vector. -/
@[expose]
def code (m : Fin 7 → ℕ) : ℕ :=
  m 0 + 5*(m 1 + 5*(m 2 + 5*(m 3 + 5*(m 4 + 5*(m 5 + 5*m 6)))))

private theorem split {a b c d : ℕ} (ac : a ≤ 4) (bc : b ≤ 4)
    (eq : a + 5 * c = b + 5 * d) : a = b ∧ c = d := by omega

theorem Four.decode {m : Fin 7 → ℕ} (h : Four m) {p : Triple} {u : Fin 7}
    (eq : code m = code (counts p u)) : m = counts p u := by
  have left (i : Fin 7) : m i ≤ 4 :=
    (single_le_sum (s := univ) (f := m) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.1.le
  have right (i : Fin 7) : counts p u i ≤ 4 := by
    unfold counts
    split_ifs <;> decide
  unfold code at eq
  obtain ⟨a, eq⟩ := split (left 0) (right 0) eq
  obtain ⟨b, eq⟩ := split (left 1) (right 1) eq
  obtain ⟨c, eq⟩ := split (left 2) (right 2) eq
  obtain ⟨d, eq⟩ := split (left 3) (right 3) eq
  obtain ⟨e, eq⟩ := split (left 4) (right 4) eq
  obtain ⟨f, g⟩ := split (left 5) (right 5) eq
  funext i
  fin_cases i <;> assumption

end ConductorDescent.Interval.Digits
