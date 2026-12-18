module

public import ConductorDescent.Further.AtFortyFour.Fibres.Leading
public import ConductorDescent.Further.AtFortyFour.Masks.Walsh
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Two consequences of the cell equations

In characteristic three subtracting the two families of equations
factors out the difference of the two masks. A single zero sign row
cannot suffice if a fibre is empty and one colour occurs just once.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

private theorem recover (u : I → E) (j : I) (hj : u j = 0)
    (i : I) (h : ∀ t, row u t ≠ 0 → t = i) : u = 0 := by
  have support : row u = fun t => if t = i then row u i else 0 := by
    funext t
    by_cases e : t = i
    · simp [e]
    rw [ite_eq_right e]
    exact not_not.mp (mt (h t) e)
  have eq := (row_twice u j).trans hj
  rw [support] at eq
  have at_i : row u i = 0 := by
    generalize row u i = a at eq ⊢
    fin_cases i <;> fin_cases j <;> simpa [row] using eq
  apply row_zero
  rw [support, at_i]
  simp

namespace Kernel

variable {k : Bool} {x y z a b : I → E} {m : Masks}

private theorem combine (h : Kernel k m x y z a b) :
    corr k (x+y+z) (a-b) = 0 ∧ corr k (x-y) (a-b) = corr k (x+y+z) b := by
  constructor
  · funext d
    rw [corr, Pi.zero_apply]
    refine Eq.trans ?_ ((congrArg₂ (· - ·) (h.second d) (h.first d)).trans (sub_self _))
    simp only [← sum_sub_distrib]
    apply sum_congr rfl
    intro c _
    simp only [Pi.add_apply, Pi.sub_apply]
    linear_combination (y c * a (plus k c d) - x c * b (plus k c d)) * three_zero
  funext d
  rw [← sub_eq_zero, corr, corr, ← sum_sub_distrib, ← neg_zero, ← h.first d,
    ← sum_neg_distrib]
  apply sum_congr rfl
  intro c _
  simp only [Pi.add_apply, Pi.sub_apply]
  linear_combination -(x c * b (plus k c d)) * three_zero

private theorem nontrivial (h : Kernel k m x y z a b)
    (dis : Disjoint (occupiedBy m true) (occupiedBy m false))
    (total : x+y+z = 0) (eq : x-y = 0) : False := by
  obtain ⟨c, nz⟩ := h.live
  have both : x c = y c := congrFun (sub_eq_zero.mp eq) c
  have left : x c = 0 := by
    by_cases l : m true c = 0
    · exact h.left c l
    rw [both]
    apply h.right c
    by_contra r
    exact disjoint_left.mp dis (mem_filter.mpr ⟨mem_univ _, l⟩)
      (mem_filter.mpr ⟨mem_univ _, r⟩)
  have right := both.symm.trans left
  have rest : z c = 0 := by simpa [left,right] using congrFun total c
  simp [left, right, rest] at nz

private theorem only (u v : I → E) (hz : corr k u v = 0) (i : I) (ne : row u i ≠ 0) :
    row v i = 0 :=
  (mul_eq_zero.mp (sign_product k (fun d => congrFun hz d) i)).resolve_left ne

theorem deficiency (h : Kernel k m x y z a b)
    (dis : Disjoint (occupiedBy m true) (occupiedBy m false)) :
    ∃ i, row (a-b) i = 0 := by
  by_contra! injective
  have force (u : I → E) (hz : corr k u (a-b) = 0) : u = 0 :=
    row_zero fun i => not_not.mp fun ne => injective i (only _ _ hz i ne)
  have total := force _ h.combine.1
  apply h.nontrivial dis total
  apply force
  rw [h.combine.2, total]
  funext d
  simp [corr]

theorem lone (h : Kernel k m x y z a b)
    (dis : Disjoint (occupiedBy m true) (occupiedBy m false))
    (j : I) (empty : m true j = 0 ∧ m false j = 0) (i : I)
    (unique : ∀ t, row (a-b) t = 0 → t = i) (ne : row b i ≠ 0) : False := by
  obtain ⟨zero, eq⟩ := h.combine
  have total : x+y+z = 0 := by
    apply row_zero
    intro t
    by_contra nz
    have no := only _ _ zero t nz
    have ht := unique t no
    subst t
    have real := singular_real zero nz unique
    have hc := congrArg (fun v : I → E => row v i) eq
    rw [real_row _ _ _ _ real, real_row _ _ _ _ real, no, mul_zero] at hc
    exact mul_ne_zero nz ne hc.symm
  apply h.nontrivial dis total
  refine recover _ j ?_ i ?_
  · simp [h.left j empty.1, h.right j empty.2]
  intro t nz
  apply unique
  refine only (k := k) (x-y) _ ?_ t nz
  rw [eq, total]
  funext d
  simp [corr]

end Kernel

end ConductorDescent.FortyFour
