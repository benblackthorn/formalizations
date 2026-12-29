module

public import BHP7Frame

public section

/-! Optional exact pivot input for just one ordered coefficient matrix.
No prescribed pivot choice, shared sign data, or numerical rank claim. -/
noncomputable section
namespace Butson.EightGap.Spin

/-- Pivot and free coordinate maps together with the multiplier of the pivot equations. -/
structure PivotFrame (K J E : Type) (r d : ℕ) where
  /-- Insert a vector into the pivot columns. -/
  C : Matrix E (Fin r) K
  /-- Insert a vector into the free columns. -/
  U : Matrix E (Fin d) K
  /-- Read off the pivot coordinates. -/
  W : Matrix (Fin r) E K
  /-- Read off the free coordinates. -/
  V : Matrix (Fin d) E K
  /-- Row multiplier used to solve for the pivot coordinates. -/
  Q : Matrix (Fin r) J K

namespace PivotFrame

variable {K I J E G : Type} [Field K]

private theorem associate [Fintype J] [Fintype E]
    (A : Matrix I J K) (B : Matrix J E K) (D : Matrix E G K) :
    A * B * D = A * (B * D) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private theorem right_add [Fintype J]
    (A : Matrix I J K) (B D : Matrix J E K) :
    A * (B + D) = A * B + A * D := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private theorem right_sub [Fintype J]
    (A : Matrix I J K) (B D : Matrix J E K) :
    A * (B - D) = A * B - A * D := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem left_sub [Fintype J]
    (A B : Matrix I J K) (D : Matrix J E K) :
    (A - B) * D = A * D - B * D := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem right_eye [Fintype J] [DecidableEq J] (A : Matrix I J K) :
    A * (1 : Matrix J J K) = A := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Matrix.one_apply_eq, mul_one]
  · intro k _ h
    rw [Matrix.one_apply_ne h, mul_zero]

private theorem left_eye [Fintype I] [DecidableEq I] (A : Matrix I J K) :
    (1 : Matrix I I K) * A = A := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Matrix.one_apply_eq, one_mul]
  · intro k _ h
    rw [Matrix.one_apply_ne (Ne.symm h), zero_mul]

variable [Fintype E] [Fintype J] {r d : ℕ}

/-- Product of the row multiplier with the free columns of the system. -/
@[expose] def coeff (p : PivotFrame K J E r d) (B : Matrix J E K) : Matrix (Fin r) (Fin d) K :=
  p.Q * B * p.U

/-- Kernel columns and complementary projection constructed by pivot elimination. -/
def frame (p : PivotFrame K J E r d) (B : Matrix J E K) : Frame K J E d :=
  ⟨p.U - p.C * p.coeff B, p.V, p.C * p.Q⟩

variable [DecidableEq E]

/-- C,U inject pivot/free coordinates, W,V read them back; Q is the
pivot decoder. Test the free-column identity on every original row. -/
@[expose] def Pass (p : PivotFrame K J E r d) (B : Matrix J E K) : Prop :=
  p.V * p.U = 1 ∧ p.V * p.C = 0 ∧ p.U * p.V + p.C * p.W = 1 ∧
  p.Q * B * p.C = 1 ∧ B * p.U = B * p.C * p.coeff B

theorem checks (p : PivotFrame K J E r d) (B : Matrix J E K) (h : p.Pass B) :
    (p.frame B).Checks B := by
  obtain ⟨vu, vc, decomp, pivot, free⟩ := h
  have decoder : p.Q * B = p.W + p.coeff B * p.V := by
    calc
      _ = p.Q * B * (p.U * p.V + p.C * p.W) := by rw [decomp, right_eye]
      _ = p.W + p.coeff B * p.V := by
        rw [right_add, ← associate (p.Q * B) p.U p.V, ← associate (p.Q * B) p.C p.W,
          pivot, left_eye, coeff, add_comm]
  change B * (p.U - p.C * p.coeff B) = 0 ∧
    p.V * (p.U - p.C * p.coeff B) = 1 ∧
    (p.U - p.C * p.coeff B) * p.V + p.C * p.Q * B = 1
  refine ⟨?_, ?_, ?_⟩
  · rw [right_sub, ← associate B p.C (p.coeff B), free, sub_self]
  · have z : (0 : Matrix (Fin d) (Fin r) K) * p.coeff B = 0 := by
      apply Matrix.ext
      intro i j
      simp [Matrix.mul_apply]
    rw [right_sub, ← associate p.V p.C (p.coeff B), vc, z, sub_zero, vu]
  · rw [left_sub, associate p.C (p.coeff B) p.V, associate p.C p.Q B, decoder,
      right_add, add_comm (p.C * p.W), ← add_assoc, sub_add_cancel, decomp]

end PivotFrame
end Butson.EightGap.Spin
end
