module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Completing a row basis by coordinate vectors

Begin with the identity or by including a prescribed nonzero row.
Replace coordinate vectors as long as we can. For a coordinate vector
that remains, Cramer's rule gives a column annihilated by every row.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {κ : Type} {R : κ → ι → ℤ} {A : Matrix ι ι ℤ}

/-- A nonsingular square of original rows and indispensable coordinate rows. -/
structure Full (R : κ → ι → ℤ) (A : Matrix ι ι ℤ) : Prop where
  nz : A.det ≠ 0
  rows : ∀ i, (∃ j, A i = R j) ∨
    A i = Pi.single i 1 ∧ ∀ j, (R j ᵥ* A.adjugate) i = 0

theorem replaced (A : Matrix ι ι ℤ) (i : ι) (r : ι → ℤ) :
    (A.updateRow i r).det = (r ᵥ* A.adjugate) i := by
  rw [← det_transpose, ← updateCol_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec,
    ← adjugate_transpose, mulVec_transpose]

private theorem finish (s : Finset ι) (nz : A.det ≠ 0)
    (free : ∀ i ∈ s, A i = Pi.single i 1) (used : ∀ i ∉ s, ∃ j, A i = R j) :
    ∃ B, Full R B ∧ ∀ i ∉ s, B i = A i := by
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    by_cases stop : ∀ i ∈ s, ∀ j, (R j ᵥ* A.adjugate) i = 0
    · refine ⟨A, ⟨nz, ?_⟩, fun _ _ => rfl⟩
      intro i
      by_cases hi : i ∈ s
      · exact Or.inr ⟨free i hi, stop i hi⟩
      exact Or.inl (used i hi)
    push Not at stop
    obtain ⟨i, hi, j, good⟩ := stop
    let B := A.updateRow i (R j)
    have bnz : B.det ≠ 0 := by simpa only [B, replaced] using good
    have bf : ∀ k ∈ s.erase i, B k = Pi.single k 1 := by
      intro k hk
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hk
      exact (updateRow_ne ne).trans (free k mem)
    have bu : ∀ k ∉ s.erase i, ∃ j, B k = R j := by
      intro k hk
      by_cases ne : k = i
      · subst k
        exact ⟨j, updateRow_self⟩
      obtain ⟨m, hm⟩ := used k (fun h => hk (Finset.mem_erase.mpr ⟨ne, h⟩))
      exact ⟨m, (updateRow_ne ne).trans hm⟩
    obtain ⟨C, hc, keep⟩ := ih _ (Finset.erase_ssubset hi) bnz bf bu
    exact ⟨C, hc, fun k hk =>
      (keep k (fun h => hk (Finset.mem_of_mem_erase h))).trans
        (updateRow_ne (show k ≠ i by rintro rfl; contradiction))⟩

omit [Fintype ι] in
private theorem unitRow (i : ι) : (1 : Matrix ι ι ℤ) i = Pi.single i 1 := by
  funext j
  simp only [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem complete (R : κ → ι → ℤ) : ∃ A, Full R A := by
  obtain ⟨A, h, _⟩ := finish (R := R) Finset.univ (A := 1)
    (by simp) (fun i _ => unitRow i) (by simp)
  exact ⟨A, h⟩

theorem include_row (R : κ → ι → ℤ) (j : κ) (nz : R j ≠ 0) :
    ∃ A, Full R A ∧ ∃ i, A i = R j := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp nz
  let A := (1 : Matrix ι ι ℤ).updateRow i (R j)
  have good : A.det ≠ 0 := by simpa [A, replaced] using hi
  have free : ∀ k ∈ Finset.univ.erase i, A k = Pi.single k 1 :=
    fun k h => (updateRow_ne (Finset.mem_erase.mp h).1).trans (unitRow k)
  have used : ∀ k ∉ Finset.univ.erase i, ∃ j, A k = R j := by
    intro k h
    have eq : k = i := by simpa using h
    subst k
    exact ⟨j, updateRow_self⟩
  obtain ⟨B, h, keep⟩ := finish _ good free used
  exact ⟨B, h, i, (keep i (by simp)).trans updateRow_self⟩

end ConductorDescent.Further.Minors
