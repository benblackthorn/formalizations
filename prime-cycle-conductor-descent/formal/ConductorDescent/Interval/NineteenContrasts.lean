module

public import ConductorDescent.Interval.NineteenSigns
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Two integer contrasts of a fifth-root word

Their cyclic correlations are multiples of the same two
contrasts. This keeps both embeddings of the real quadratic
part in one integer calculation.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {e f : G → Fin 5} {t s : G} {i j d : Fin 5}

/-- The quadratic character modulo five. -/
@[expose]
def chi : Fin 5 → ℤ := ![0,1,-1,-1,1]

/-- Five times the indicator of zero minus the constant function. -/
@[expose]
def spike : Fin 5 → ℤ := ![4,-1,-1,-1,-1]

/-- A correlation on the digits alone. -/
@[expose]
def corr (a b : Fin 5 → ℤ) (d : Fin 5) : ℤ := ∑ j, a (d+j) * b j

theorem chi_chi (d : Fin 5) : corr chi chi d = spike d := by
  rw [corr,Fin.sum_univ_five]
  fin_cases d <;> decide

theorem spike_spike (d : Fin 5) : corr spike spike d = 5 * spike d := by
  rw [corr,Fin.sum_univ_five]
  fin_cases d <;> decide

theorem chi_spike (d : Fin 5) : corr chi spike d = 5 * chi d := by
  rw [corr,Fin.sum_univ_five]
  fin_cases d <;> decide

/-- Evaluation on the difference counts including both corrections. -/
@[expose]
def pooled (e f : G → Fin 5) (t : G) (w : Fin 5 → ℤ) : ℤ :=
  (∑ d, (tally e f t d : ℤ) * w d) + 2 * w 0

theorem pooled_mul (e f : G → Fin 5) (t : G) (w : Fin 5 → ℤ) (k : ℤ) :
    pooled e f t (fun d => k * w d) = k * pooled e f t w := by
  simp only [pooled, mul_add,mul_sum,mul_left_comm k]

theorem Histograms.pooled_spike (h : Histograms e f) (t : G) :
    pooled e f t spike = if t = 1 then 160 else 0 := by
  rw [pooled,Fin.sum_univ_five]
  by_cases eq : t = 1
  · norm_num [eq,at_zero,h.size,spike]
  rw [ite_eq_right eq,h.zero t eq]
  have := h.recorded eq
  norm_num [spike]
  omega

theorem Histograms.pooled_chi (h : Histograms e f) (t : G) :
    pooled e f t chi = 28 * sign e f t := by
  rw [pooled,Fin.sum_univ_five]
  by_cases eq : t = 1
  · norm_num [eq,at_zero,h.size,chi,sign_zero]
  have := h.recorded eq
  norm_num [chi]
  omega

end ConductorDescent.Interval.Nineteen
