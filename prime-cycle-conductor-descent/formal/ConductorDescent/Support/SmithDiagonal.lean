module

public import ConductorDescent.Statements.SmithSteps
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-!
# The exponent in Smith coordinates

A torsion vector has zero coordinate at every zero diagonal entry.
Each nonzero diagonal entry is detected by the corresponding unit vector.
-/

public section

namespace ConductorDescent

open Finset

variable {h n d : ℕ} [NeZero h] {M : Comparisons h n} {z : Fin n → ℕ}

private theorem kills_diagonal (diag : ComparisonDiagonal M z) :
    KillsComparisonTorsion M d ↔ ∀ i, z i ≠ 0 → z i ∣ d := by
  obtain ⟨_, U, image⟩ := diag
  have test (a : ℕ) (y : Fin n → ℤ) :
      InComparisonImage M (fun i => (a : ℤ) * y i) ↔
        ∀ i, (z i : ℤ) ∣ (a : ℤ) * U y i := by
    change InComparisonImage M ((a : ℤ) • y) ↔ _
    rw [image, map_smul]
    rfl
  constructor
  · intro kill i nz
    obtain ⟨y, eq⟩ := U.surjective (fun j => if i = j then 1 else 0)
    have hy : InComparisonImage M (fun j => (z i : ℤ) * y j) := by
      rw [test, eq]
      intro j
      by_cases same : i = j <;> simp [same]
    have dvd := (test _ _).mp (kill y ⟨z i, Nat.pos_of_ne_zero nz, hy⟩) i
    exact Int.natCast_dvd_natCast.mp (by simpa [eq] using dvd)
  rintro all y ⟨a, pos, mem⟩
  rw [test] at mem ⊢
  intro i
  by_cases zero : z i = 0
  · have eq := mem i
    rw [zero, Nat.cast_zero, zero_dvd_iff] at eq
    rw [(mul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr pos.ne'), mul_zero]
    exact dvd_zero _
  exact dvd_mul_of_dvd_left (by exact_mod_cast all i zero) _

private theorem last_exists (z : Fin n → ℕ) : ∃ d, LastInvariant z d := by
  classical
  by_cases empty : ∀ i, z i = 0
  · exact ⟨1, Or.inl ⟨empty, rfl⟩⟩
  push Not at empty
  obtain ⟨j, hj⟩ := empty
  let S := univ.filter fun i => z i ≠ 0
  have some : S.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  refine ⟨_, Or.inr ⟨S.max' some, (mem_filter.mp (S.max'_mem some)).2, rfl, ?_⟩⟩
  intro i later
  exact by_contra fun nz => later.not_ge (le_max' S i (mem_filter.mpr ⟨mem_univ _, nz⟩))

private theorem last_is_exponent (diag : ComparisonDiagonal M z) (last : LastInvariant z d) :
    IsSmithExponent M d := by
  rcases last with ⟨empty, rfl⟩ | ⟨i, nz, rfl, endi⟩
  · exact ⟨by decide, (kills_diagonal diag).mpr fun j ne => (ne (empty j)).elim,
      fun _ pos _ => pos⟩
  refine ⟨Nat.pos_of_ne_zero nz, (kills_diagonal diag).mpr ?_, ?_⟩
  · exact fun j hj => diag.1 j i (le_of_not_gt fun gt => hj (endi j gt))
  exact fun _ pos kill => Nat.le_of_dvd pos ((kills_diagonal diag).mp kill i nz)

theorem smith_equation :
  ∀ (h n : ℕ) [NeZero h] (M : Comparisons h n) (z : Fin n → ℕ),
    ComparisonDiagonal M z → ∀ d, LastInvariant z d ↔ IsSmithExponent M d := by
  intro h n _ M z diag d
  refine ⟨last_is_exponent diag, fun minimal => ?_⟩
  obtain ⟨e, last⟩ := last_exists z
  have other := last_is_exponent diag last
  have eq := Nat.le_antisymm (minimal.2.2 e other.1 other.2.1) (other.2.2 d minimal.1 minimal.2.1)
  exact eq.symm ▸ last

theorem smith_equation_statement : SmithEquation := smith_equation

end ConductorDescent
