module

public import ConductorDescent.Interval.ForceRead

/-!
# Restrictions on the eight cycles at each lag

Retain a candidate only if all six nonzero differences fit
their endpoint minima and every missing pair is compatible
with both directions of the pigeonhole condition.
-/

public section

namespace ConductorDescent.Interval.Force

universe u v

open Boundary Finset Digits Third
open scoped Classical

/-- Nonzero differences in the grade group. -/
@[expose]
def differences : List (Fin 7) := [1,2,3,4,5,6]

/-- Multiplicities permitted in the fibre over one step. -/
@[expose]
def accepted (p : Shape) (x y : Row) (m : Fin 7 → ℕ) : Bool :=
  differences.all fun d =>
    decide (m d * 7 ≤ ceiling p.1 x d + ceiling p.2 y d) &&
    (decide (0 < m d) || differences.all fun e =>
      decide (e ≤ d) || decide (0 < m e) || (safe p.1 x d e && safe p.2 y d e))

theorem nz {d : Fin 7} (hd : d ∈ differences) : d ≠ 0 := by
  rintro rfl
  exact (by decide : (0 : Fin 7) ∉ differences) hd

variable {G : Type u} [Group G] [Fintype G] {π : G →* Nine.Three} {t : G}
  {p : Shape} {a b : G → Fin 49} {ε : Bool} {m : Fin 7 → ℕ}

theorem accept (h : Oriented a b p ε) (n : Fintype.card G = 27)
    (onto : Function.Surjective π) (v : Valid p.1) (w : Valid p.2)
    (pos : π t = Multiplicative.ofAdd 1) (u : Uniform (pooled a (signed ε b) t) m) :
    accepted p (read (table π (grade ∘ a)) p.1)
      (read (table (view π ε) (grade ∘ b)) p.2) m = true := by
  have diag := h.diagram n onto
  have pos' := (view_turn π ε t).trans pos
  have eq (d : Fin 7) (hd : d ∈ differences) :
      column (grade ∘ a) t d + column (grade ∘ b) (turn ε t) d = m d * 7 := by
    simpa only [signed_grade, signed_column, nz hd, ↓reduceIte, add_zero] using u.difference d
  simp only [accepted, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  intro d hd
  refine ⟨?_, ?_⟩
  · rw [← eq d hd]
    exact Nat.add_le_add (ceiling_read diag.left v pos d) (ceiling_read diag.right w pos' d)
  refine or_iff_not_imp_left.mpr fun z e he => or_iff_not_imp_left.mpr fun k => ?_
  obtain ⟨ed, ez⟩ := not_or.mp k
  have ne : d ≠ e := ne_of_lt (lt_of_not_ge ed)
  have l := eq d hd
  have r := eq e he
  exact ⟨safe_read diag.left v n onto pos ne (by omega) (by omega),
    safe_read diag.right w n (view_onto onto ε) pos' ne (by omega) (by omega)⟩

end ConductorDescent.Interval.Force
