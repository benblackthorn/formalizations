/- Fresh swap chart. A bounded walk retains original unit edges.
   The four equality systems share a single state space. -/
module

public import BHT11SwapGraph
public import BHPrimeFiveFact

import Mathlib.FieldTheory.Finite.Basic

public section

namespace Butson.ShiftChart.Swap.Graph.All
noncomputable section

attribute [local instance] fivePrime

theorem five : (5 : F) = 0 := by
  simpa using (ZMod.natCast_self 5)

theorem two_ne : (2 : F) ≠ 0 := by
  intro e
  apply (one_ne_zero : (1 : F) ≠ 0)
  calc
    (1 : F) = 5 - 2 * 2 := by ring
    _ = 0 := by rw [five, e, zero_mul, sub_zero]

theorem two_sq : (2 : F)^2 = -1 := by
  calc
    _ = (5 : F) - 1 := by ring
    _ = _ := by rw [five, zero_sub]

theorem sq_split {n : F} (hn : n ≠ 0) : n^2 = 1 ∨ n^2 = -1 := by
  have hf : n^5 = n := ZMod.pow_card n
  have h : (n^2 - 1) * (n^2 - (-1)) = 0 := by
    apply mul_left_cancel₀ hn
    calc
      _ = n^5 - n := by ring
      _ = n * 0 := by rw [hf, sub_self, mul_zero]
  exact (mul_eq_zero.mp h).imp sub_eq_zero.mp sub_eq_zero.mp

theorem same_sq {x y : F} (e : x^2 = y^2) : x = y ∨ x = -y := by
  have h : (x-y) * (x-(-y)) = 0 := by
    calc
      _ = x^2 - y^2 := by ring
      _ = 0 := sub_eq_zero.mpr e
  exact (mul_eq_zero.mp h).imp sub_eq_zero.mp sub_eq_zero.mp

/-- Exceptional block permutation exchanging three and four. -/
@[expose] def twist (x : F) : F := perm 4 x

theorem four_three : (4 : F) ≠ 3 := by
  intro h
  have e : (4 : F) - 3 = 1 := by ring
  rw [h, sub_self] at e
  exact zero_ne_one e

theorem twist_three : twist 3 = 4 := by simp [twist, perm_apply]
theorem twist_four : twist 4 = 3 := by simp [twist, perm_apply, four_three]

theorem twist_fixed {x : F} (h : x ≠ 3) (k : x ≠ 4) : twist x = x := by
  simp [twist, perm_apply, h, k]

theorem twist_one : twist 1 = 1 := by
  apply twist_fixed
  · intro h
    have e : (3 : F) - 1 = 2 := by ring
    rw [← h, sub_self] at e
    exact two_ne e.symm
  · intro h
    have e : (4 : F) + 1 = 0 := by
      calc
        _ = (5 : F) := by ring
        _ = 0 := five
    rw [← h] at e
    exact two_ne ((by ring : (2 : F) = 1 + 1).trans e)

theorem twist_sq (x : F) : (twist x - 1)^2 = (x-1)^2 := by
  have e : (4 : F) - 1 = -(3 - 1) := by
    calc
      _ = (5 : F) - (3-1) := by ring
      _ = _ := by rw [five, zero_sub]
  by_cases a : x = 3
  · subst x
    rw [twist_three, e, neg_sq]
  by_cases b : x = 4
  · subst x
    rw [twist_four, e, neg_sq]
  rw [twist_fixed a b]

/-- A walk of at most the given budget. Idle budget adds no edges. -/
inductive Walk : ℕ → State → State → Prop
  | stay (n : ℕ) (x : State) : Walk n x x
  | step {u : F} (hu : u ≠ 0) (s i t j : F) :
      Walk 1 (left u s i t j) (right u s i t j)
  | symm {n : ℕ} {x y : State} (p : Walk n x y) : Walk n y x
  | trans {m n : ℕ} {x y z : State} (p : Walk m x y) (q : Walk n y z) :
      Walk (m+n) x z

theorem Walk.path {n : ℕ} {x y : State} (p : Walk n x y) : Path allUnits x y := by
  induction p with
  | stay n x => exact Path.refl x
  | step hu s i t j => exact Path.edge (U := allUnits) hu s i t j
  | symm p ih => exact Path.symm ih
  | trans p q ih ij => exact Path.trans ih ij

end
end Butson.ShiftChart.Swap.Graph.All
