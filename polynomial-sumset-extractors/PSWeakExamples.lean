module

public import PolynomialSums
import PSNonempty
import PSFurtherResults

/-! Affine sections and weak read-once programs for polynomials of degree at most four. -/

public section
noncomputable section
open Classical
namespace PolynomialSums.Examples

private theorem weak_parameters {C : ℕ} (hC : 0 < C) :
    ∃ t k : ℕ, 1 ≤ t ∧ 2 ≤ k ∧ k + t + 2 < 4 * k ∧
      C * 2 ^ (2 * 1) * (4 * k) ≤ t ^ 2 ∧ C * 2 ^ (2 * 1) * t ≤ k ∧
      C * 2 ^ (2 * 1) * (4 * k) ≤ k ^ 2 * t ^ 2 := by
  let A := C * 2 ^ (2 * 1)
  let t := A * (4 * A)
  let k := A * t
  have hA : 4 ≤ A := by change 4 ≤ C * 4; omega
  have ht : 1 ≤ t := Nat.mul_pos (by omega) (by omega)
  have hk : 2 ≤ k := (show 2 ≤ A by omega).trans (Nat.le_mul_of_pos_right _ ht)
  have htk : t ≤ k := Nat.le_mul_of_pos_left _ (by omega)
  have hn : A * (4 * k) ≤ t ^ 2 := by
    unfold k
    rw [← Nat.mul_assoc 4, ← Nat.mul_assoc A, sq]
  exact ⟨t, k, ht, hk, by omega, hn, le_rfl,
    hn.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))⟩

/-- At threshold one half the affine section test fails with probability at most
`2^(-4k)` in dimension `4k`. -/
theorem weak_sections_applied :
    ∃ t k : ℕ, 1 ≤ t ∧ 2 ≤ k ∧ k + t + 2 < 4 * k ∧
      Rare (fun f : Coeff (4 * k) 4 => ¬ SectionTest false t k 1 (eval f)) (4 * k) := by
  obtain ⟨C, hC, tail⟩ := weak_sections 2 le_rfl
  obtain ⟨t, k, ht, hk, gap, hn, hsize, hq⟩ := weak_parameters hC
  exact ⟨t, k, ht, hk, gap, tail (4 * k) t k 1 (4 * k) le_rfl ht hn hsize (by omega) hq⟩

/-- The correlation bound holds for all weak programs outside an exceptional
set of polynomials of probability at most `2^(-4k)`. -/
theorem weak_program_lower_applied :
    ∃ t k : ℕ, 1 ≤ t ∧ 2 ≤ k ∧ k + t + 2 < 4 * k ∧
      Rare (fun f : Coeff (4 * k) 4 => ¬ ProgramBound false t k 1 (eval f)) (4 * k) := by
  obtain ⟨C, hC, tail⟩ := weak_program_lower 2 le_rfl
  obtain ⟨t, k, ht, hk, gap, hn, hsize, hq⟩ := weak_parameters hC
  exact ⟨t, k, ht, hk, gap, tail (4 * k) t k 1 (4 * k) le_rfl ht hn hsize (by omega) hq⟩

/-- A polynomial passing the affine section test satisfies the weak program
bound at the same threshold and dimensions. Its correlation with a weak program
that reads one main input bit and ignores one auxiliary bit is at most three quarters. -/
theorem test_transfer_applied :
    ∃ t k : ℕ, 1 ≤ t ∧ 2 ≤ k ∧ k + t + 2 < 4 * k ∧
      ∃ f : Coeff (4 * k) 4,
        SectionTest false t k 1 (eval f) ∧ ProgramBound false t k 1 (eval f) ∧
        ∃ (P : Program (4 * k + 1) 1) (j : Fin (4 * k)),
          P.IsWeak ∧ (∀ x, P.run x = mainBits (4 * k) 1 x j) ∧
          programCorrelation (eval f) P ≤ 3 / 4 := by
  obtain ⟨C, hC, tail⟩ := weak_sections 2 le_rfl
  obtain ⟨t, k, ht, hk, gap, hn, hsize, hq⟩ := weak_parameters hC
  have room : k + t ≤ 4 * k := by omega
  have rare := tail (4 * k) t k 1 (4 * k) le_rfl ht hn hsize room hq
  obtain ⟨f, hf⟩ := exists_good_of_rare rare (by omega)
  have good := not_not.mp hf
  let j : Fin (4 * k) := ⟨0, by omega⟩
  let P : Program (4 * k + 1) 1 :=
    { root := .inl 0
      query := fun _ => LinearMap.proj (Fin.castAdd 1 j)
      branch := fun _ b => .inr b
      forward := fun _ _ _ h => by cases h }
  have weak : P.IsWeak := by
    intro v _
    have empty : {u | u ∈ P.ancestors v ∧ u ≠ v} = ∅ := by
      ext u
      simp [Subsingleton.elim u v]
    rw [Program.strictPast, empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot]
    exact fun h => one_ne_zero (show (1 : F) = 0 from LinearMap.congr_fun h (fun _ => 1))
  refine ⟨t, k, ht, hk, gap, f, good,
    test_transfer (4 * k) t k 1 ht (by omega) room false (eval f) good,
    P, j, weak, fun _ => rfl, ?_⟩
  have bound := test_transfer (4 * k) t k 1 ht (by omega) room false (eval f) good 1 1 P weak
  have htk : t ≤ k := (Nat.le_mul_of_pos_left t (Nat.mul_pos hC (by decide))).trans hsize
  have space : (2 : ℝ) ^ (k + t + 4) ≤ 2 ^ (4 * k) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at space
  refine bound.trans ?_
  rw [Nat.cast_one, pow_one, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith only [space]

end PolynomialSums.Examples
