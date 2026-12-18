module

public import ConductorDescent.SmallNorm.MarkedBlocks
public import ConductorDescent.SmallNorm.ShortCompletion
import ConductorDescent.SmallNorm.EightArrays
import ConductorDescent.SmallNorm.EightSevenths
import ConductorDescent.SmallNorm.SingleTail
import ConductorDescent.SmallNorm.Generators

/-!
# Canonical forms of the two short completions

Rephase the companion so that the chosen generator of the 105th
roots gives the specified exponents at once. In the seventh-root
case the complementary choices of marks then have opposite sums.
-/

public section

namespace ConductorDescent.SmallNorm.Time

open Boundary Finset

universe u

variable {k n q s : ℕ} {ξ : ℂ} {D : Fin n → ℕ} {G : Type u} [Group G] [Fintype G]
  {A B : G → ℂ}

theorem marks_legal (h : IsPrimitiveRoot ξ 105) (qd : q ∣ k)
    (step : s * q = 105) (all : ∀ i, s ∣ D i) : AllLetters k (marks ξ D) := by
  apply letters_rowBag
  intro i
  obtain ⟨j, eq⟩ := all i
  change ξ ^ D i ∈ roots k
  rw [eq, pow_mul]
  exact letter_of_dvd qd (letter_pow (h.pow (by decide) step.symm).pow_eq_one)

theorem first_marks (ξ : ℂ) : marks ξ heptad = {1, ξ ^ 15, ξ ^ 45} := by
  rw [marks, Eight.row_array, Fin.sum_univ_three]
  change ({ξ ^ 0} + {ξ ^ 15} + {ξ ^ 45} : Multiset ℂ) = _
  simp

theorem other_marks (ξ : ℂ) : marks ξ rest = {ξ ^ 30, ξ ^ 60, ξ ^ 75, ξ ^ 90} := by
  rw [marks, Eight.row_array, Fin.sum_univ_four]
  change ({ξ ^ 30} + {ξ ^ 60} + {ξ ^ 75} + {ξ ^ 90} : Multiset ℂ) = _
  simp

omit [Group G] in
theorem opposite_marks (h : IsPrimitiveRoot ξ 105)
    (eq : rowSum B + (marks ξ rest).sum = 0) : rowSum B = (marks ξ heptad).sum := by
  have all : marks ξ heptad + marks ξ rest = cycleBag 7 1 := by
    rw [first_marks, other_marks, Eight.array_seven h]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add, one_mul]
    ac_rfl
  apply add_right_cancel (b := (marks ξ rest).sum)
  rw [eq, ← Multiset.sum_add, all, cycle_sum (by decide)]

theorem fifth_marks (h : IsPrimitiveRoot ξ 105) :
    marks ξ fifteen = fifteenBag (ξ ^ 21) (ξ ^ 35) := by
  have inv : (ξ ^ 21)⁻¹ = ξ ^ 84 := by
    apply ((mul_eq_one_iff_eq_inv₀ (pow_ne_zero 21 (h.ne_zero (by decide)))).mp _).symm
    rw [← pow_add]
    exact h.pow_eq_one
  rw [marks, Eight.row_array, Fin.sum_univ_four, fifteenBag, inv, ← pow_mul]
  change ({ξ ^ 0} + {ξ ^ 70} + {ξ ^ 21} + {ξ ^ 84} : Multiset ℂ) = _
  simp

omit [Group G] in
private theorem undo {a : ℂ} (ha : a ≠ 0) {X : Multiset ℂ}
    (eq : rowSum B + (X.map (a * ·)).sum = 0) :
    rowSum (phase a⁻¹ B) + X.sum = 0 := by
  rw [Multiset.sum_map_mul_left, add_eq_zero_iff_eq_neg] at eq
  rw [rowSum_phase, eq, mul_neg, inv_mul_cancel_left₀ ha]
  change -(X.map id).sum + X.sum = 0
  rw [Multiset.map_id, neg_add_cancel]

theorem canonical_marks (ho : Odd k) (pair : (A, B) ∈ legendrePairs k G)
    (zero : rowSum A = 0) :
    ∃ C, (A, C) ∈ legendrePairs k G ∧ ∃ ξ : ℂ, IsPrimitiveRoot ξ 105 ∧
      ((7 ∣ k ∧ (rowSum C + (marks ξ heptad).sum = 0 ∨ rowSum C + (marks ξ rest).sum = 0)) ∨
        (15 ∣ k ∧ rowSum C + (marks ξ fifteen).sum = 0)) := by
  obtain ⟨r, hr, M, forms, total⟩ := short_completion ho pair zero
  have first := phase_second ho.pos pair hr
  rcases forms with ⟨sd, S, part, rfl⟩ | ⟨fd, u, w, hu, hw, rfl⟩
  · obtain ⟨T, _, side, a, ha, v, hv, left, right⟩ := seventh_coordinates part
    obtain ⟨ξ, h, _, _, rfl⟩ :=
      generator (root_primitive 3 (by decide)) (root_primitive 5 (by decide)) hv
    have nz := letter_ne_zero (by decide : 7 ≠ 0) ha
    have second := phase_second ho.pos first (letter_of_dvd sd (invPhase ⟨a, ha⟩).2)
    refine ⟨_, second, ξ, h, .inl ⟨sd, ?_⟩⟩
    rcases side with rfl | rfl
    · left
      apply undo nz
      rw [left] at total
      simpa only [first_marks, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, mul_one, ← pow_mul, Nat.reduceMul] using total
    right
    apply undo nz
    rw [right] at total
    simpa only [other_marks, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      ← pow_mul, Nat.reduceMul] using total
  obtain ⟨ξ, h, rfl, rfl, _⟩ := generator hw hu (root_primitive 7 (by decide))
  exact ⟨_, first, ξ, h, .inr ⟨fd, by rwa [fifth_marks h]⟩⟩

end ConductorDescent.SmallNorm.Time
