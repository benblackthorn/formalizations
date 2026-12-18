module

public import ConductorDescent.Interval.DigitsQuotient

/-!
# A bound on the possible grade counts at a single lag

The two corrections at exponent zero consume at least two
cycles at grade zero. The remaining six grades, counted with
multiplicity, sum to zero modulo seven.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {a b : G → Fin 49}

/-- The short arithmetic test on a corrected eight-cycle list. -/
@[expose]
def Eight (m : Fin 7 → ℕ) : Prop :=
  (∑ d, m d) = 8 ∧ 2 ≤ m 0 ∧ (∑ d, m d * d.val) % 7 = 0

theorem Admissible.lag (h : Admissible a b) (n : Fintype.card G = 27)
    {t : G} (ne : t ≠ 1) :
    ∃ m, Eight m ∧ Uniform (pooled a b t) m := by
  obtain ⟨m, u⟩ := h.2.2 t ne
  refine ⟨m, ⟨u.eight n, ?_, ?_⟩, u⟩
  · rw [← show grade 0 = 0 from rfl, ← u.lag]
    simp
  have weightSum : (∑ x, (grade (pooled a b t x)).val) = weight a t + weight b t := by
    rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
    simp only [pooled, adjoin, Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr,
      show grade 0 = 0 from rfl, Fin.val_zero, zero_add, weight]
  have valid := h.weighted t
  rw [← weightSum, u.sums (fun j => (grade j).val)] at valid
  simp only [grade_join, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    show ∀ x y : ℕ, x * (7 * y) = 7 * (x * y) from fun x y => mul_left_comm _ _ _,
    ← mul_sum] at valid
  have dv : 7 * 7 ∣ 7 * (∑ d, m d * d.val) := Nat.modEq_zero_iff_dvd.mp valid
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7) dv)

end ConductorDescent.Interval.Digits
