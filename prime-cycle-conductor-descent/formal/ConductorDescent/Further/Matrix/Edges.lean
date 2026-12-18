module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# A determinant of incidences

If a vector gives row values divisible by t, its entrywise remainders lie
in the kernel. Apply this with t the determinant and the vectors the columns
of the adjugate. A nonsingular incidence matrix has an integral inverse.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {ι : Type} [Fintype ι]

/-- A missing endpoint denotes the fixed coordinate zero. -/
@[expose]
def Edge (u : ι → ℤ) : Prop :=
  ∃ a b : Option ι, ∀ x, u ⬝ᵥ x = a.elim 0 x - b.elim 0 x

theorem Edge.neg {u : ι → ℤ} (h : Edge u) : Edge (-u) := by
  obtain ⟨a, b, eq⟩ := h
  exact ⟨b, a, fun x => by rw [neg_dotProduct, eq, neg_sub]⟩

theorem edge_zero : Edge (0 : ι → ℤ) :=
  ⟨none, none, fun x => by simp⟩

theorem edge_single [DecidableEq ι] (i : ι) : Edge (Pi.single i 1) :=
  ⟨some i, none, fun x => by simp [single_dotProduct]⟩

theorem Edge.remainders {u x : ι → ℤ} (h : Edge u) (t : ℤ) (d : t ∣ u ⬝ᵥ x) :
    u ⬝ᵥ (fun i => x i % t) = 0 := by
  obtain ⟨a, b, eq⟩ := h
  rw [eq] at d ⊢
  have step (c : Option ι) : c.elim 0 (fun i => x i % t) = c.elim 0 x % t := by
    cases c <;> simp
  rw [step, step, sub_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  exact Int.emod_eq_zero_of_dvd d

variable [DecidableEq ι]

theorem kernel_eq_zero {A : Matrix ι ι ℤ} (nz : A.det ≠ 0) {v : ι → ℤ}
    (hv : A *ᵥ v = 0) : v = 0 := by
  have h := congrArg (fun w => A.adjugate *ᵥ w) hv
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at h
  exact (smul_eq_zero.mp h).resolve_left nz

private theorem adjugate_entry {A : Matrix ι ι ℤ} (nz : A.det ≠ 0)
    (edges : ∀ i, Edge (A i)) (i j : ι) : A.det ∣ A.adjugate i j := by
  have h : A *ᵥ (fun k => A.adjugate k j % A.det) = 0 := by
    funext a
    apply (edges a).remainders
    refine ⟨(1 : Matrix ι ι ℤ) a j, ?_⟩
    exact congrArg (fun B => B a j) (mul_adjugate A)
  exact Int.dvd_of_emod_eq_zero (congrFun (kernel_eq_zero nz h) i)

/-- A square matrix of incidences has determinant in {-1, 0, 1}. -/
theorem edge_bound (A : Matrix ι ι ℤ) (edges : ∀ i, Edge (A i)) : |A.det| ≤ 1 := by
  by_cases nz : A.det = 0
  · simp [nz]
  choose B hb using adjugate_entry nz edges
  have eq : A.adjugate = A.det • Matrix.of B := Matrix.ext hb
  have inverse : A * Matrix.of B = 1 := by
    have h := mul_adjugate A
    rw [eq, Matrix.mul_smul] at h
    ext i j
    exact mul_left_cancel₀ nz (congrArg (fun M => M i j) h)
  have unit : IsUnit A.det := by
    apply isUnit_of_dvd_one
    exact ⟨(Matrix.of B).det, by rw [← det_mul, inverse, det_one]⟩
  rcases Int.isUnit_iff.mp unit with h | h <;> simp [h]

end ConductorDescent.Further.Minors
