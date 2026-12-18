module

public import ConductorDescent.Interval.Peak.Columns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Inner products after taking out the constant functions
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Uneven

open Matrix
open scoped ComplexOrder

/-- The real cardinal of the time group. -/
@[expose] noncomputable def order (G : Type u) [Fintype G] : ℝ := Fintype.card G

/-- The mean-zero part of a translate. -/
@[expose] noncomputable def centered (S : Finset G) (g x : G) : ℝ :=
  (if x*g ∈ S then 1 else 0) - S.card / order G

theorem center_dot (S T : Finset G) (g h : G) :
    ∑ x, centered S g x * centered T h x =
      cuts S T (g⁻¹*h) - (S.card:ℝ)*T.card / order G := by
  simp only [centered,sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_translate_indicator_mul,sum_translate_indicator,sum_const,card_univ,nsmul_eq_mul]
  have hn : order G ≠ 0 := by unfold order; exact_mod_cast Fintype.card_ne_zero
  change _ - _ - (_ - order G * _ * _) = _
  field_simp
  ring

theorem center_one (g h : G) :
    ∑ x, centered {1} g x * centered {1} h x =
      (if g⁻¹*h = 1 then 1 else 0) - 1 / order G := by
  rw [center_dot]
  by_cases b : g⁻¹*h = 1 <;> simp [cuts,filter_singleton,b]

/-- Inner product at lag t after subtracting the mean in each row. -/
@[expose] noncomputable def inner (X Y : Column G) (t : G) : ℝ :=
  X.entry Y t - ((X.a.card:ℝ)*Y.a.card + X.b.card*Y.b.card) / order G

/-- Value of the translated, centered column at the specified row and time. -/
@[expose] noncomputable def test (X : Column G) (g : G) (z : Bool × G) : ℝ :=
  centered (if z.1 then X.a else X.b) g z.2

theorem test_dot (X Y : Column G) (g h : G) :
    ∑ z, test X g z * test Y h z = inner X Y (g⁻¹*h) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [test,ite_true,Bool.false_eq_true,ite_false,center_dot,inner,
    Column.entry,Nat.cast_add]
  ring

end Uneven

end ConductorDescent.Interval.Peak
