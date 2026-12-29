module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic

public section

/-! Real Hadamard input: signs and the row law, not a second
orthogonality assumption. The Gram energy is an identity of finite
sums. All uses of a reciprocal order are restricted to nonempty J. -/

noncomputable section
namespace Butson.EightGap

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Real sign matrix with the scaled identity row Gram. -/
structure RealHadamard (K : Matrix J J ℝ) : Prop where
  /-- Each entry is one or minus one. -/
  sign : ∀ i j, K i j = 1 ∨ K i j = -1
  /-- Squared row lengths equal the order and distinct rows are orthogonal. -/
  rows : ∀ i k, (∑ l, K i l * K k l) = if i = k then (Fintype.card J : ℝ) else 0

/-- Inner product of two columns of the real factor. -/
def gram (K : Matrix J J ℝ) (j l : J) := ∑ i, K i j * K i l

namespace RealHadamard
variable {K : Matrix J J ℝ}

theorem square (h : RealHadamard K) (i j : J) : K i j * K i j = 1 := by
  rcases h.sign i j with e | e <;> simp [e]

theorem diagonal (h : RealHadamard K) (j : J) :
    gram K j j = (Fintype.card J : ℝ) := by
  simp [gram, h.square]

theorem energy (h : RealHadamard K) (j : J) :
    (∑ l, (gram K j l) ^ 2) = (Fintype.card J : ℝ) ^ 2 := by
  calc
    _ = ∑ l, ∑ i, ∑ k, K i j * K k j * (K i l * K k l) := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [pow_two, gram, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    _ = ∑ i, ∑ k, K i j * K k j * (∑ l, K i l * K k l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = ∑ _ : J, (Fintype.card J : ℝ) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [h.rows, ite_eq_left rfl, h.square, one_mul]
      · intro k _ ne
        rw [h.rows, ite_eq_right (Ne.symm ne), mul_zero]
    _ = _ := by simp [pow_two]

theorem columns (h : RealHadamard K) (j l : J) :
    (∑ i, K i j * K i l) = if j = l then (Fintype.card J : ℝ) else 0 := by
  by_cases eq : j = l
  · subst l
    rw [ite_eq_left rfl]
    exact h.diagonal j
  rw [ite_eq_right eq]
  let d := fun k => (gram K j k) ^ 2 - if k = j then (Fintype.card J : ℝ) ^ 2 else 0
  have nn (k : J) (_ : k ∈ Finset.univ) : 0 ≤ d k := by
    by_cases e : k = j
    · subst k
      simp [d, h.diagonal]
    · simpa only [d, ite_eq_right e, sub_zero] using sq_nonneg (gram K j k)
  have sum : (∑ k, d k) = 0 := by
    unfold d
    rw [Finset.sum_sub_distrib, h.energy]
    simp
  have z := (Finset.sum_eq_zero_iff_of_nonneg nn).mp sum l (Finset.mem_univ l)
  have z2 : gram K j l * gram K j l = 0 := by
    simpa only [d, ite_eq_right (Ne.symm eq), sub_zero, pow_two] using z
  exact (mul_eq_zero.mp z2).elim id id

end RealHadamard
end Butson.EightGap
end
