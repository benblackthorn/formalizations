module

public import ConductorDescent.Interval.ShapeGenerator

/-!
# Lifting a common window of differences

If both rows fit into intervals of width strictly less than half
the prime, their directed differences agree modulo that prime only
when they agree over the integers.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k p q : ℕ} {x : Label k} {f : Place → Label k} {v : Place → ℤ}

/-- Diameter of the three entries and the mark. -/
@[expose]
def width (a : Fin 3 → ℤ) :=
  max 0 (max (a 0) (max (a 1) (a 2))) - min 0 (min (a 0) (min (a 1) (a 2)))

private theorem small_gap (a : Fin 3 → ℤ) (i j : Option (Fin 3)) :
    |gap a i j| ≤ width a := by
  have bounds (t : Option (Fin 3)) : min 0 (min (a 0) (min (a 1) (a 2))) ≤ t.elim 0 a ∧
      t.elim 0 a ≤ max 0 (max (a 0) (max (a 1) (a 2))) := by
    rcases t with _ | u
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    change _ ≤ a u ∧ a u ≤ _
    rcases show u = 0 ∨ u = 1 ∨ u = 2 by omega with rfl | rfl | rfl <;> omega
  have := bounds i
  have := bounds j
  unfold width gap
  rw [abs_le]
  omega

theorem narrow (a b : Fin 3 → ℤ) (l : 2 * width a < (q : ℤ))
    (r : 2 * width b < (q : ℤ)) (s : Edge) :
    2 * |edge (pair a b) s| < (q : ℤ) := by
  rcases s with s | s
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (small_gap a s.1 s.2) (by decide)) l
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (small_gap b s.1 s.2) (by decide)) r

private theorem on_edges (x : Label k) (v : Place → ℤ) (e : Edge) :
    edge (fun i => v i • x) e = edge v e • x := by
  rcases e with ⟨_ | i, _ | j⟩ | ⟨_ | i, _ | j⟩ <;>
    simp [edge, gap, sub_smul]

theorem window (ord : addOrderOf x = q) {c : ℤ}
    (small : ∀ e, 2 * |edge v e| < (q : ℤ)) (eq : ∀ i, v i • x = c • f i) :
    Fits f v := by
  intro s t d
  have hit (e : Edge) : edge v e • x = c • edge f e := by
    rw [← on_edges, funext eq, ← edge_smul]
    rfl
  have mod := (residue ord _ _).mp ((hit s).trans ((congrArg (c • ·) d).trans (hit t).symm))
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero,
    Int.natCast_dvd] at mod
  have less : (edge v s - edge v t).natAbs < q := by
    have a := small s
    have b := small t
    rw [← Int.natCast_natAbs] at a b
    omega
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt mod less))

end ConductorDescent.Interval.Shape
