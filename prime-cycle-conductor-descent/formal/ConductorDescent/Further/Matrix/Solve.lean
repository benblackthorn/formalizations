module

public import ConductorDescent.Further.Matrix.Complete

/-!
# Dividing a vector of comparison values

The adjugate supplies a solution after multiplying by the determinant.
Set the values of the extra coordinate rows to zero. Their adjugate columns
are invisible to the original comparisons.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {κ : Type} {R : κ → ι → ℤ} {A : Matrix ι ι ℤ}

/-- All simultaneous divisible values can be divided at the cost of d. -/
@[expose]
def Clears (R : κ → ι → ℤ) (d : ℕ) : Prop :=
  ∀ (x : ι → ℤ) (a : ℤ), (∀ j, a ∣ R j ⬝ᵥ x) →
    ∃ y, ∀ j, a * (R j ⬝ᵥ y) = (d : ℤ) * (R j ⬝ᵥ x)

omit [DecidableEq ι] in
theorem Clears.multiple {d e : ℕ} (h : Clears R d) (dvd : d ∣ e) : Clears R e := by
  obtain ⟨t, rfl⟩ := dvd
  intro x a good
  obtain ⟨y, hy⟩ := h x a good
  refine ⟨(t : ℤ) • y, fun j => ?_⟩
  rw [dotProduct_smul, smul_eq_mul, mul_left_comm, hy, Nat.cast_mul, ← mul_assoc,
    mul_comm (t : ℤ)]

theorem Full.divide (h : Full R A) (x : ι → ℤ) (a : ℤ) (ok : ∀ j, a ∣ R j ⬝ᵥ x) :
    ∃ y, ∀ j, a * (R j ⬝ᵥ y) = A.det * (R j ⬝ᵥ x) := by
  have lift (i : ι) : ∃ w : ℤ, ∀ j, (R j ᵥ* A.adjugate) i * (a * w) =
      (R j ᵥ* A.adjugate) i * (A *ᵥ x) i := by
    rcases h.rows i with ⟨k, hk⟩ | ⟨_, hk⟩
    · obtain ⟨w, hw⟩ := ok k
      exact ⟨w, fun _ => by simp only [mulVec_apply, Matrix.row_def, hk, hw]⟩
    exact ⟨0, fun j => by simp [hk j]⟩
  choose w hw using lift
  refine ⟨A.adjugate *ᵥ w, fun j => ?_⟩
  calc
    _ = (R j ᵥ* A.adjugate) ⬝ᵥ (a • w) := by
      rw [dotProduct_mulVec, dotProduct_smul, smul_eq_mul]
    _ = (R j ᵥ* A.adjugate) ⬝ᵥ (A *ᵥ x) := Finset.sum_congr rfl fun i _ => hw i j
    _ = _ := by rw [dotProduct_mulVec, vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one,
                   smul_dotProduct, smul_eq_mul]

theorem Full.clears (h : Full R A) : Clears R A.det.natAbs := by
  intro x a ok
  obtain ⟨y, hy⟩ := h.divide x a ok
  rcases Int.natAbs_eq A.det with e | e
  · exact ⟨y, fun j => (hy j).trans (congrArg (· * (R j ⬝ᵥ x)) e)⟩
  exact ⟨-y, fun j => by rw [dotProduct_neg, mul_neg, hy, ← neg_mul, neg_eq_iff_eq_neg.mpr e]⟩


end ConductorDescent.Further.Minors
