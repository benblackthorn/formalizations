module

public import ConductorDescent.Interval.DigitsInputs
import ConductorDescent.Interval.Test
import ConductorDescent.Interval.Counting

/-!
# A discrete formulation of the last alphabet equality

The occurrence tests also suffice. Each grade of a completed
or corrected list contributes its common multiplicity times a
vanishing geometric sum.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

private theorem colour_sum (d : Fin 7) : (∑ c, phase (join d c)) = 0 := by
  have h : IsPrimitiveRoot (root 49 ^ 7) 7 := (root_primitive _ (by decide)).pow (by decide) rfl
  simp only [phase, join, pow_add, pow_mul, ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => (root 49 ^ 7) ^ j), h.geom_sum_eq_zero (by decide),
    mul_zero]

theorem Uniform.zero {I : Type u} [Fintype I] {e : I → Fin 49} {m : Fin 7 → ℕ}
    (h : Uniform e m) {W : I → ℂ} (eq : ∀ x, W x = phase (e x)) :
    ∑ x, W x = 0 := by
  have sum : (∑ x, W x) = ∑ j, (count e j : ℂ) * phase j := by
    simp only [count, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul,
      ite_mul, one_mul, zero_mul]
    rw [sum_comm (s := univ) (t := univ) (f := fun j x => if e x = j then phase j else 0)]
    simp [eq]
  rw [sum, ← digits.sum_comp, Fintype.sum_prod_type]
  unfold Uniform at h
  simp only [h, show ∀ d c, digits (d, c) = join d c from fun _ _ => rfl, grade_join,
    ← mul_sum, colour_sum, mul_zero, sum_const_zero]

variable {G : Type u} [Group G] [Fintype G]

theorem Admissible.pair {a b : G → Fin 49} (h : Admissible a b) :
    (phase ∘ a, phase ∘ b) ∈ normalizedPairs 49 G := by
  have row (f : G → Fin 49) : IsRow 49 (phase ∘ f) :=
    fun _ => letter_pow (root_primitive _ (by decide)).pow_eq_one
  have total (f : G → Fin 49) (p : ∃ m, Uniform (adjoin f) m) : rowSum (phase ∘ f) = -1 := by
    obtain ⟨_, u⟩ := p
    have eq := u.zero (adjoin_phase f)
    rw [Fintype.sum_option] at eq
    exact eq_neg_of_add_eq_zero_right eq
  refine ⟨⟨row _, row _, fun t ne => ?_⟩, total _ h.1, total _ h.2.1⟩
  obtain ⟨_, u⟩ := h.2.2 t ne
  have eq := u.zero (pooled_phase a b t)
  rw [corrected_sum] at eq
  exact eq_neg_of_add_eq_zero_right eq

theorem equality_iff (n : Fintype.card G = 27) :
    normalizedPairs 49 G = normalizedPairs 7 G ↔
      ∀ (a b : G → Fin 49), Admissible a b → ∀ x, grade (a x) = 0 ∧ grade (b x) = 0 := by
  constructor
  · intro eq a b h x
    have pair := h.pair
    rw [eq] at pair
    exact ⟨(phase_base _).mp (pair.1.1 x), (phase_base _).mp (pair.1.2.1 x)⟩
  intro all
  refine Set.Subset.antisymm ?_ (normalized_mono (by decide : 7 ∣ 49))
  rintro ⟨A, B⟩ pair
  obtain ⟨a, rfl⟩ := encode (W := A) pair.1.1
  obtain ⟨b, rfl⟩ := encode (W := B) pair.1.2.1
  have h := all a b (admissible n pair)
  exact ⟨⟨fun x => (phase_base _).mpr (h x).1, fun x => (phase_base _).mpr (h x).2,
    pair.1.2.2⟩, pair.2⟩

end ConductorDescent.Interval.Digits
