module

public import ConductorDescent.Interval.DigitsCode
public import ConductorDescent.Statements.Cycles
import ConductorDescent.Interval.Normalization

/-!
# A constant number of occurrences at each colour

In a fixed cycle, a target occurs once if its seventh power
matches that of the cycle and never otherwise.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {I : Type u} [Fintype I]

/-- The number of occurrences of an exponent. -/
@[expose]
def count (e : I → Fin 49) (j : Fin 49) : ℕ := ∑ x, if e x = j then 1 else 0

/-- The multiplicities of a union of seven-cycles. -/
@[expose]
def Uniform (e : I → Fin 49) (m : Fin 7 → ℕ) : Prop :=
  ∀ j, count e j = m (grade j)

private theorem cycle {p : ℕ} [Fintype (Phase p)] (c w : ℂ) (nc : c ≠ 0) :
    (∑ z : Phase p, if c * z.val = w then 1 else 0 : ℕ) =
      if w ^ p = c ^ p then 1 else 0 := by
  by_cases h : w ^ p = c ^ p
  · rw [ite_eq_left h]
    let z : Phase p := ⟨w / c, by
      change (w / c) ^ p = 1
      rw [div_pow, h, div_self (pow_ne_zero _ nc)]⟩
    have iff (v : Phase p) : c * v.val = w ↔ v = z := by
      rw [mul_comm, ← eq_div_iff nc, Subtype.ext_iff]
    simp only [iff, sum_ite_eq' univ z, mem_univ, ite_true]
  rw [ite_eq_right h]
  refine sum_eq_zero fun z _ => ite_eq_right ?_
  rintro rfl
  exact h (by rw [mul_pow, z.2, mul_one])

theorem uniform {e : I → Fin 49} {W : I → ℂ} {j : ℕ}
    (split : SplitsIntoCycles j 7 W) (eq : ∀ x, W x = phase (e x)) :
    ∃ m, Uniform e m := by
  let : Fintype (Phase 7) :=
    (Set.finite_of_encard_eq_coe (encard_roots (by decide : 0 < 7))).fintype
  obtain ⟨c, one, f, val⟩ := split
  refine ⟨fun d => ∑ i, if (root 49 ^ 7) ^ d.val = c i ^ 7 then 1 else 0, fun a => ?_⟩
  have target (x : I) : e x = a ↔ W x = phase a := by rw [eq, phase_inj.eq_iff]
  rw [count, ← f.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have ne : c i ≠ 0 := fun h => by simpa [h] using one i
  simp only [target, val, cycle (p := 7) (c i) (phase a) ne, phase_grade]

theorem count_mass (e : I → Fin 49) : (∑ j, count e j) = Fintype.card I := by
  simp only [count]
  rw [sum_comm]
  simp

theorem Uniform.mass {e : I → Fin 49} {m : Fin 7 → ℕ} (h : Uniform e m) :
    (∑ d, m d) * 7 = Fintype.card I := by
  rw [← count_mass e, ← digits.sum_comp, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  unfold Uniform at h
  simp only [h, show ∀ d c, digits (d, c) = join d c from fun _ _ => rfl, grade_join,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

end ConductorDescent.Interval.Digits
