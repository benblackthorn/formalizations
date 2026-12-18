module

public import ConductorDescent.Interval.Peak.Normalize
import ConductorDescent.Interval.Peak.Majorize
import ConductorDescent.Interval.Peak.Project
import ConductorDescent.Interval.Peak.Estimate
import Mathlib.Tactic.FieldSimp

/-!
# Bounding the order from the entrywise square
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Full

open Matrix
open scoped ComplexOrder

namespace Setup

variable {k : Bool → Bool → G → ℝ}

open scoped Matrix

private theorem corner (h : Setup k) (x : Bool × G) (j : Bool) :
    ∑ t, ‖(block k ⊙ block k) x (j,t) - 1‖ =
      if x.1 = j then cost k j else 0 := by
  simp only [hadamard_apply,block,of_apply,← sq,← Complex.ofReal_pow,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  split
  next e =>
    rw [e]
    exact Equiv.sum_comp (Equiv.mulLeft x.2⁻¹) (fun t => |residual k j t|)
  next ne => simp only [h.sign _ _ ne,sub_self,abs_zero,sum_const_zero]

private theorem upper (h : Setup k) (z : Vec G) (zero : ∑ x, z x = 0) :
    (star z ⬝ᵥ (block k ⊙ block k) *ᵥ z).re ≤ ∑ x, cost k x.1 * ‖z x‖^2 := by
  refine (abs_bound _ z ?_ zero).trans_eq ?_
  · intro x y
    have s : block k x y = block k y x := by
      simpa [block] using h.symm y.1 x.1 (y.2⁻¹*x.2)
    simp only [hadamard_apply,s]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type,Fintype.sum_bool,h.corner,h.corner]
  rcases x with ⟨i,g⟩
  cases i <;> simp

theorem card_le (h : Setup k) (lo : 43 ≤ Fintype.card G) (odd : Odd (Fintype.card G)) :
    Fintype.card G ≤ 72 := by
  obtain ⟨r,w,pos,large,unit,ev,zero⟩ := h.unit_vector lo odd
  let z : Vec G := fun x => w x ^ 2 / (cost k x.1:ℂ)
  have zs : ∑ x, z x = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [z,← sum_div,zero,zero_div,sum_const_zero]
  let a := ∑ x, (‖w x‖ ^ 2)^2 / cost k x.1
  have e : star (fun i => w i ^ 2) ⬝ᵥ z = (a:ℂ) := by
    simp only [dotProduct,Pi.star_apply,z,← mul_div_assoc,norm_entry,norm_pow,a,
      Complex.ofReal_sum,Complex.ofReal_div]
  have bound : r^2*a^2 ≤ a := by
    refine ((lower h.psd pos.le unit ev e).trans (h.upper z zs)).trans_eq ?_
    apply sum_congr rfl
    intro x _
    have cp := h.cost_pos x.1
    simp only [z,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp]
    field_simp
  have cp : 0 < (Fintype.card G:ℝ)*(cost k true + cost k false) :=
    mul_pos (by exact_mod_cast Fintype.card_pos) (add_pos (h.cost_pos _) (h.cost_pos _))
  have cs : 1 ≤ (Fintype.card G:ℝ)*(cost k true + cost k false)*a := by
    have s := sq_sum_div_le_sum_sq_div univ (fun i => ‖w i‖ ^ 2)
      (g := fun x => cost k x.1) (fun x _ => h.cost_pos _)
    rw [unit,one_pow,Fintype.sum_prod_type,Fintype.sum_bool] at s
    simp only [sum_const,card_univ,nsmul_eq_mul,← mul_add] at s
    rw [mul_comm]
    exact (div_le_iff₀ cp).mp s
  have pa : 0 < a := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one cs) cp.le
  exact_mod_cast small (by exact_mod_cast Fintype.card_pos) large h.cap pa bound cs

end Setup

end Full

end ConductorDescent.Interval.Peak
