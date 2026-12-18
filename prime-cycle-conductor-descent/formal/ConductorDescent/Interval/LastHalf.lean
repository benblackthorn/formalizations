module

public import ConductorDescent.Interval.LastProfile
import ConductorDescent.Interval.AssemblyBags

/-!
# At least half the labels coincide

Before the two corrections, measure agreements by the
multiplicity of ratio one. Writing other ratios with the
same orientation fixes the signs in all subsequent sums.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {q r s m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ} {d e z : ℂ}

/-- One label occurs on at least half the sites. Each other label is small. -/
structure Half (A : G → ℂ) (d : ℂ) (m : ℕ) : Prop where
  row : IsRow 1001 A
  valid : IsLetter 7 d
  large : Fintype.card G ≤ 2 * powerCount 143 d (rowBag A)
  small : ∀ z, z ≠ d → powerCount 143 z (rowBag A) ≤ m

theorem Profile.half (h : Profile A d q r s)
    (bound : (Fintype.card G = 24 ∧ m = 2) ∨ (Fintype.card G = 26 ∧ m = 3)) :
    Half A d m := by
  have opt := h.cases
  refine ⟨h.row, h.valid, ?_, fun z ne => ?_⟩
  · have main := h.value d h.valid
    rw [ite_eq_left (rfl : d = d)] at main
    split at main <;> omega
  by_cases valid : IsLetter 7 z
  · have eq := h.value z valid
    rw [ite_eq_right ne] at eq
    split at eq <;> omega
  suffices powerCount 143 z (rowBag A) = 0 by omega
  apply Multiset.count_eq_zero.mpr
  intro hit
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hit
  exact valid (projected (letters_rowBag _ h.row a ha))

variable [Group G]

/-- Pooled occurrences of one oriented ratio, before adding the two corrections. -/
@[expose]
noncomputable def hits (A B : G → ℂ) (t : G) (z : ℂ) : ℕ :=
  powerCount 143 z (products t A) + powerCount 143 z (products t B)

theorem hits_one (A B : G → ℂ) (t : G) :
    powerCount 143 1 (rowBag (correctedList A B t)) = 2 + hits A B t 1 := by
  rw [corrected_count, hits, add_assoc]

theorem hits_other (A B : G → ℂ) (t : G) (ne : z ≠ 1) :
    powerCount 143 z (rowBag (correctedList A B t)) = hits A B t z := by
  rw [Assembly.corrected, powerCount_add, powerCount_add, hits]
  have zero : powerCount 143 z {1, 1} = 0 := by simp [powerCount, ne]
  rw [zero, add_zero]

omit [Fintype G] in
theorem power_eq (row : IsRow 1001 A) (t x : G) (z : ℂ) :
    (A x * star (A (x * t))) ^ 143 = z ↔ A x ^ 143 = z * A (x * t) ^ 143 := by
  rw [star_eq_inv (by decide : 1001 ≠ 0) (row _), ← div_eq_mul_inv, div_pow,
    div_eq_iff (pow_ne_zero _ (letter_ne_zero (by decide) (row _)))]

omit [Fintype G] in
theorem power_eq_one (row : IsRow 1001 A) (t x : G) :
    (A x * star (A (x * t))) ^ 143 = 1 ↔ A x ^ 143 = A (x * t) ^ 143 := by
  rw [power_eq row, one_mul]

end ConductorDescent.Interval.Last
