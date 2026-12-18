module

public import ConductorDescent.Interval.GramSigns

/-!
# The incidences of the original generators

Each generator uses two coordinates. Its matrix products count
common coordinates. At an occupied coordinate the absolute total
coefficient is precisely the number of incidences there.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I]

/-- Number of generators using a coordinate. -/
@[expose]
noncomputable def uses (c : I → V I → ℤ) (q : Axis I) : ℕ :=
  (univ.filter fun i => coordinate (c i) q ≠ 0).card

/-- The coordinates used by a single generator. -/
@[expose]
noncomputable def active (C : Finset (Axis I)) (c : I → V I → ℤ) (i : I) :=
  C.filter fun q => coordinate (c i) q ≠ 0

namespace Data

variable [Nonempty I] {A : Data I} {u : V I} {S : Finset (V I)}
  {c : I → V I → ℤ}

theorem Simple.usage_div (s : A.Simple u S)
    (rep : ∀ i, A.B (combine S (c i)) = A.B (atom i))
    {d : ℕ} (h : ∀ q ∈ A.axes S, d ∣ uses c q) : d = 1 := by
  have each (q) (hq : q ∈ A.axes S) : (d : ℤ) ∣ coordinate (total c) q := by
    rw [coordinate_total]
    by_cases some_use : ∃ i, coordinate (c i) q ≠ 0
    · obtain ⟨i, hi⟩ := some_use
      have eq : (∑ j, coordinate (c j) q) = (uses c q : ℤ) * coordinate (c i) q := by
        rw [uses, ← nsmul_eq_mul, ← sum_const, sum_filter]
        apply sum_congr rfl
        intro j _
        split
        · exact s.sign rep j i hq (by assumption) hi
        · simp_all only [ne_eq, not_not]
      rw [eq]
      exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast (h _ hq)) _
    push Not at some_use
    rw [sum_eq_zero (fun i _ => some_use i)]
    exact dvd_zero _
  have one : (d : ℤ) ∣ 1 := divides rep fun x hx => by
    rw [one_mul]
    exact s.coordinate_divides each x hx
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by simpa using one))

theorem Simple.incidence (s : A.Simple u S)
    (rep : ∀ i, A.B (combine S (c i)) = A.B (atom i)) (i j : I) :
    A.B (atom i) (atom j) =
      ((active (A.axes S) c i).filter (fun q => coordinate (c j) q ≠ 0)).card := by
  rw [s.dot rep, active, filter_filter, ← sum_boole]
  apply sum_congr rfl
  intro q hq
  by_cases hi : coordinate (c i) q = 0
  · simp [hi]
  by_cases hj : coordinate (c j) q = 0
  · simp [hj]
  rw [ite_eq_left ⟨hi, hj⟩, s.sign rep i j hq hi hj]
  have bound := s.small rep j hq
  rcases show coordinate (c j) q = -1 ∨ coordinate (c j) q = 1 by omega with h | h <;>
    rw [h] <;> decide

theorem Simple.share (s : A.Simple u S)
    (rep : ∀ i, A.B (combine S (c i)) = A.B (atom i)) {i j : I}
    (adj : A.B (atom i) (atom j) ≠ 0) :
    ∃ q ∈ active (A.axes S) c i, q ∈ active (A.axes S) c j := by
  rw [s.incidence rep] at adj
  obtain ⟨q, hq⟩ := card_pos.mp (Nat.pos_of_ne_zero (fun h => adj (by rw [h, Nat.cast_zero])))
  obtain ⟨mem, nz⟩ := mem_filter.mp hq
  exact ⟨q, mem, mem_filter.mpr ⟨(mem_filter.mp mem).1, nz⟩⟩

theorem Simple.two_axes (s : A.Simple u S)
    (rep : ∀ i, A.B (combine S (c i)) = A.B (atom i)) (i : I) :
    (active (A.axes S) c i).card = 2 := by
  have eq := s.incidence rep i i
  have fixed : (active (A.axes S) c i).filter (fun q => coordinate (c i) q ≠ 0) =
      active (A.axes S) c i := filter_true_of_mem fun _ h => (mem_filter.mp h).2
  rw [A.diag, fixed] at eq
  omega

theorem Simple.row_count (s : A.Simple u S)
    (rep : ∀ i, A.B (combine S (c i)) = A.B (atom i)) (i : I) :
    ∑ q ∈ active (A.axes S) c i, uses c q = A.R := by
  apply Nat.cast_injective (R := ℤ)
  rw [← A.row]
  simp only [s.incidence rep, uses, Nat.cast_sum, ← sum_boole]
  exact sum_comm

end Data

end ConductorDescent.Interval.Gram
