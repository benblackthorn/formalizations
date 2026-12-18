module

public import ConductorDescent.Interval.MotionEdges

/-!
# Linear combinations preserve directed equalities

The same combination may be read before and after taking the pth
power. If it has a ratio between two coordinates in every integer
summand, that ratio carries over to the rotations.
-/

public section

namespace ConductorDescent.Interval.Motion

universe u v

open Boundary Finset Labels
open scoped Classical

variable {k : ℕ} {x : Place → Label k} {I : Type} [Fintype I]
  {v : I → Place → ℤ} {c : I → Label k}

theorem value_pow (x : Label k) (j : ℕ) : value (j • x) = value x ^ j :=
  Units.val_pow_eq_pow_val _ _

theorem value_zpow (x : Label k) (j : ℤ) : value (j • x) = value x ^ j :=
  Units.val_zpow_eq_zpow_val _ _

theorem root_value (x : Label k) : value x ∈ roots k :=
  (mem_rootsOfUnity' k _).mp x.toMul.property

theorem value_ne (x : Label k) : value x ≠ 0 := x.toMul.val.ne_zero

private theorem read_edge (v : I → Place → ℤ) (c : I → Label k) (t : Edge) :
    edge (fun j => ∑ i, v i j • c i) t = ∑ i, edge (v i) t • c i := by
  rcases t with ⟨a, b⟩ | ⟨a, b⟩ <;> cases a <;> cases b <;>
    simp [edge, gap, sub_smul, sum_sub_distrib]

theorem combine {m : ℕ} (h : ∀ i, Fits x (v i)) (c : I → Label m) :
    Fits x (fun j => ∑ i, v i j • c i) := by
  intro s t eq
  rw [read_edge, read_edge]
  exact sum_congr rfl (fun i _ => by rw [h i s t eq])

theorem ratio (v : I → Place → ℤ) (c : I → Label k)
    {j l : Place} {a : ℤ} (h : ∀ i, v i j = a * v i l) :
    (∑ i, v i j • c i) = a • ∑ i, v i l • c i := by
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [h, mul_smul]

end ConductorDescent.Interval.Motion
