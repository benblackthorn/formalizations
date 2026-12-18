module

public import ConductorDescent.Interval.Peak.Separate
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A signed realization of the combined Gram matrix
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

theorem sum_translate_indicator (S : Finset G) (g : G) :
    (∑ x, if x * g ∈ S then (1:ℝ) else 0) = S.card := by
  have h := Equiv.sum_comp (Equiv.mulRight g) (fun y => if y ∈ S then (1:ℝ) else 0)
  simp only [Equiv.coe_mulRight] at h
  exact h.trans (by simp)

theorem sum_translate_indicator_mul (g h : G) (S T : Finset G) :
    (∑ x, (if x*g ∈ S then (1:ℝ) else 0)*(if x*h ∈ T then (1:ℝ) else 0)) =
      cuts S T (g⁻¹*h) := by
  let b (x : G) := if x ∈ S ∧ x*(g⁻¹*h) ∈ T then (1:ℝ) else 0
  have eq (x : G) : b (x*g) =
      (if x*g ∈ S then (1:ℝ) else 0)*(if x*h ∈ T then (1:ℝ) else 0) := by
    by_cases m : x*g ∈ S <;> simp [b,m,← mul_assoc]
  have f := Equiv.sum_comp (Equiv.mulRight g) b
  simp only [Equiv.coe_mulRight,eq] at f
  rw [f]
  simp [b,cuts,Finset.sum_boole]
  congr 1
  ext
  simp

namespace Full

namespace Side

/-- First coordinate selects one of the rows, second one point. -/
@[expose]
def site (X : Side p G) (z : Bool × G) : Prop := z.2 ∈ if z.1 then X.a else X.b

/-- Indicator of the selected endpoint set of X at the right translate of the given time. -/
@[expose]
noncomputable def test (X : Side p G) (g : G) (z : Bool × G) : ℝ :=
  if X.site (z.1,z.2*g) then 1 else 0

variable (X Y : Side p G)

theorem sum_test (g : G) : ∑ z, X.test g z = 2*(p:ℝ) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [test,site,ite_true,Bool.false_eq_true,ite_false,
    sum_translate_indicator,X.first,X.second,two_mul]

theorem both (g h : G) :
    ∑ z, X.test g z * Y.test h z = X.entry Y (g⁻¹*h) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [test,site,ite_true,Bool.false_eq_true,ite_false,
    sum_translate_indicator_mul,entry,Nat.cast_add]

/-- The values 3 and −1 give an integer identity after multiplying
the desired Gram matrix by 8p. -/
theorem shifts (n : Fintype.card G = 4*p-1) (lo : 0 < p) (g h : G) :
    (∑ z, (4*X.test g z - 1)*(4*Y.test h z - 1)) + 2 =
      8*(p:ℝ) * (2/p * (X.entry Y (g⁻¹*h) : ℝ) - 1) := by
  have sz : (Fintype.card G : ℝ) + 1 = 4 * (p : ℝ) := by
    exact_mod_cast (show Fintype.card G + 1 = 4*p by omega)
  have e (x y : ℝ) : (4*x-1)*(4*y-1)=16*(x*y)-4*x-4*y+1 := by ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,both,sum_test,sum_const,card_univ,
    nsmul_eq_mul,mul_one,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  rw [show (Fintype.card G : ℝ) = 4*(p:ℝ) - 1 by exact eq_sub_of_add_eq sz]
  have hn : (p:ℝ) ≠ 0 := by exact_mod_cast lo.ne'
  field_simp
  ring

end Side

end Full

end ConductorDescent.Interval.Peak
