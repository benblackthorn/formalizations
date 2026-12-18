module

public import ConductorDescent.Interval.Peak.Border
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The entries and row sums after centering
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Uneven

variable {X Y : Column G}

theorem rows (X Y : Column G) (i j : Bool) : ∑ t, kern X Y p i j t = 1 := by
  have hn : order G ≠ 0 := by unfold order; exact_mod_cast Fintype.card_ne_zero
  have sum (A B : Column G) : ∑ t, inner A B t = 0 := by
    simp only [inner,sum_sub_distrib,← Nat.cast_sum,Column.total,sum_const,card_univ,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_mul]
    unfold order at *
    field_simp
    ring
  have mean : ∑ _t : G, (1:ℝ) / order G = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_one_div_cancel hn
  have e : ∑ t : G, ((if t = 1 then (1:ℝ) else 0) - 1 / order G) = 0 := by
    rw [sum_sub_distrib,mean]
    simp
  simp only [kern,sum_add_distrib,← mul_sum,sum,mean]
  by_cases z : (i && j) = true
  · simp only [ite_eq_left z,e,mul_zero,zero_add]
  simp [z]

theorem ord (n : Fintype.card G = 4*p-1) : order G = 4*(p:ℝ) - 1 := by
  apply eq_sub_of_add_eq
  unfold order
  have := Fintype.card_pos (α := G)
  exact_mod_cast (show Fintype.card G + 1 = 4*p by omega)

theorem Data.left (hp : 0 < p) (n : Fintype.card G = 4*p-1)
    (d : Data p X Y) (t : G) :
    kern X Y p true true t =
      2/(p:ℝ) * (X.entry X t + if t = 1 then (1:ℝ) else (p-1:ℝ)/(2*p-1)) - 1 := by
  have sz : (X.a.card:ℝ) = (p:ℝ)-1 := eq_sub_of_add_eq (by exact_mod_cast d.short)
  have pos : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have h1 : (2*(p:ℝ)-1) ≠ 0 := by linarith
  have h2 : ((p:ℝ)*4-1) ≠ 0 := by linarith
  simp only [kern,sign,side,ite_true,inner,sz,d.other,ord n,Bool.true_and]
  split <;> field_simp [h2] <;> ring

theorem Data.right (hp : 0 < p) (n : Fintype.card G = 4*p-1)
    (d : Data p X Y) (t : G) :
    kern X Y p false false t = 2/(p:ℝ) * (Y.entry Y t : ℝ) - 1 := by
  have pos : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have h2 : ((p:ℝ)*4-1) ≠ 0 := by linarith
  simp only [kern,sign,side,Bool.false_eq_true,ite_false,inner,d.one,d.two,ord n,
    Bool.false_and,mul_zero,add_zero]
  field_simp [h2]
  ring

theorem Data.cross (hp : 0 < p) (n : Fintype.card G = 4*p-1)
    (d : Data p X Y) (t : G) :
    kern X Y p true false t = 1 - 2/(p:ℝ) * (X.entry Y t : ℝ) ∧
    kern X Y p false true t = 1 - 2/(p:ℝ) * (Y.entry X t : ℝ) := by
  have sz : (X.a.card:ℝ) = (p:ℝ)-1 := eq_sub_of_add_eq (by exact_mod_cast d.short)
  have pos : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have h2 : ((p:ℝ)*4-1) ≠ 0 := by linarith
  simp only [kern,sign,side,ite_true,Bool.false_eq_true,ite_false,inner,sz,d.other,
    d.one,d.two,ord n,Bool.true_and,Bool.false_and,mul_zero,add_zero]
  constructor <;> field_simp [h2] <;> ring

end Uneven

end ConductorDescent.Interval.Peak
