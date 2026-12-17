module

public import PSRandom
import Mathlib.Algebra.Field.ZMod

/-! Counting binary matrices with a large left kernel. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {α β : Type} [Fintype α] [Fintype β] {t : ℕ}

private theorem exists_left_kernel_rows (M : Matrix α β F)
    (h : M.rank + t ≤ Fintype.card α) :
    ∃ A : Matrix (Fin t) α F, LinearIndependent F A.row ∧ A * M = 0 := by
  have hdim := M.vecMulLinear.finrank_range_add_finrank_ker
  rw [range_vecMulLinear, M.finrank_span_range_row, Module.finrank_fintype_fun_eq_card] at hdim
  have hker : t ≤ Module.finrank F M.vecMulLinear.ker := by omega
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hker
  refine ⟨Matrix.of fun i => (v i).val, ?_, ?_⟩
  · exact hv.map' M.vecMulLinear.ker.subtype M.vecMulLinear.ker.ker_subtype
  · exact Matrix.ext_row fun i => LinearMap.mem_ker.mp (v i).property

private theorem binary_matrix_card (α β : Type) [Fintype α] [Fintype β] :
    Nat.card (Matrix α β F) = 2 ^ (Fintype.card α * Fintype.card β) := by
  rw [Nat.card_congr Matrix.of.symm, Nat.card_fun, Nat.card_fun, ← pow_mul,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ZMod.card, Nat.mul_comm]

/-- For fixed independent left kernel rows, each row imposes one equation per column.
The choice of the rows costs at most one bit per entry of the family. -/
private theorem low_rank_count (hα : Fintype.card α = 6 * t) :
    Nat.card {M : Matrix α β F // M.rank < 5 * t} * 2 ^ (t * Fintype.card β) ≤
      Nat.card (Matrix α β F) * 2 ^ (t * Fintype.card α) := by
  let Low := {M : Matrix α β F // M.rank < 5 * t}
  have rows (M : Low) : ∃ A : Matrix (Fin t) α F, LinearIndependent F A.row ∧ A * M.val = 0 := by
    have hM := M.property
    exact exists_left_kernel_rows M.val (by omega)
  choose A hA hzero using rows
  choose! R hR using fun (W : Matrix (Fin t) α F) (hw : LinearIndependent F W.row) =>
    Matrix.mulVec_surjective_iff_exists_right_inverse.mp hw.mulVec_surjective
  let encode : Low × Matrix (Fin t) β F → Matrix α β F × Matrix (Fin t) α F :=
    fun p => (p.1.val + R (A p.1) * p.2, A p.1)
  have recover (M : Low) (N : Matrix (Fin t) β F) :
      A M * (M.val + R (A M) * N) = N := by
    rw [Matrix.mul_add, hzero, ← Matrix.mul_assoc, hR _ (hA M), Matrix.one_mul, zero_add]
  have hinj : Function.Injective encode := by
    rintro ⟨M, N⟩ ⟨M', N'⟩ heq
    obtain ⟨hmat, hrows⟩ := Prod.mk.inj heq
    have hN : N = N' := by rw [← recover M N, hmat, hrows, recover]
    subst N'
    rw [hrows] at hmat
    exact Prod.ext (Subtype.ext (add_right_cancel hmat)) rfl
  simpa only [Nat.card_prod, binary_matrix_card (Fin t), Fintype.card_fin] using
    Nat.card_le_card_of_injective encode hinj

/-- A uniform binary matrix with `6t` rows and at least `7t - 6` columns has rank below
`5t` with probability at most `2^(-t(t - 6))` for `t ≥ 6`. -/
theorem polar_rank_tail : PolarRankTail := by
  intro t ht α β _ _ hα hβ
  have hbits : t * (t - 6) + t * Fintype.card α ≤ t * Fintype.card β := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left t (by omega)
  unfold Rare
  rw [← Nat.card_eq_fintype_card]
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by decide : (0 : ℕ) < 2) (t * Fintype.card α))
  rw [Nat.mul_assoc, ← pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbits)).trans
    (low_rank_count hα)

end PolynomialSums
