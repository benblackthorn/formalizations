module

public import PolynomialSums
import PSNonempty
import PSProgramsProofsCoordinate
import PSFurtherResults
import PSRateNumerics

/-! Exact strong computation and approximation at error one quarter. -/

public section
noncomputable section
open Classical
namespace PolynomialSums.Examples

/-- In dimension `4k` the exact strong size cutoff includes programs of size `2^k`.
A single coordinate belongs to the exceptional set, whose probability is at most `2^(-k²)`. -/
theorem exact_strong_tail_applied :
    ∃ k : ℕ, 4 ≤ k ∧ 2 * 2 ^ k * 2 ^ (2 * k) < 2 ^ (4 * k) ∧
      Rare (fun f : Coeff (4 * k) 3 => ∃ (s : ℕ) (P : Program (4 * k) s),
        P.IsStrong ∧ P.run = eval f ∧ 2 * s * 2 ^ (2 * k) ≤ 2 ^ (4 * k)) (k ^ 2) ∧
      ∃ (f : Coeff (4 * k) 3) (P : Program (4 * k) 1) (i : Fin (4 * k)),
        P.IsStrong ∧ P.run = eval f ∧ eval f = (fun x => x i) := by
  obtain ⟨C, hC, tail⟩ := exact_strong_tail 2 le_rfl
  let k := C * 4
  have hk : 4 ≤ k := by omega
  have hn : C * (4 * k) ≤ k ^ 2 := by rw [← Nat.mul_assoc, sq]
  have hq : C * k ^ 2 ≤ k ^ 3 := by
    rw [pow_succ' k 2]
    exact Nat.mul_le_mul_right _ (by omega)
  have room : 2 * 2 ^ k * 2 ^ (2 * k) < 2 ^ (4 * k) := by
    rw [← pow_succ', ← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have rare := tail (4 * k) k (k ^ 2) (by omega) (by omega) hn hq
  let i : Fin (4 * k) := ⟨0, by omega⟩
  let f : Coeff (4 * k) 3 := Pi.single ⟨{i}, by simp⟩ 1
  have formula (x : V (4 * k)) : eval f x = x i := by
    simp [f, eval, Pi.single_apply, mon]
  let P : Program (4 * k) 1 :=
    { root := .inl 0
      query := fun _ => LinearMap.proj i
      branch := fun _ b => .inr b
      forward := fun _ _ _ h => by cases h }
  refine ⟨k, hk, room, rare, f, P, i, ?_, funext fun x => (formula x).symm, funext formula⟩
  apply strong_of_coordinate_edges P (fun _ => i) (fun _ => rfl)
  rintro u v ⟨a, ha⟩
  cases ha

private theorem window_parameters (A N : ℕ) :
    ∃ T : ℕ, A + 1 < T ∧ N ≤ T ^ 2 ∧ 1 ≤ T ∧ T ^ 2 < (T + 1) ^ 2 ∧
      (2 ^ T + 1) * 2 ^ (A * T) ≤ 2 ^ (T ^ 2) := by
  let T := A + N + 10
  have gap : A + 1 < T := by omega
  have hT : 1 ≤ T := by omega
  have large : N ≤ T ^ 2 := le_trans (by omega : N ≤ T) (Nat.le_self_pow (by decide) T)
  refine ⟨T, gap, large, hT, Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide), ?_⟩
  have room : A * T + T < T ^ 2 := by
    rw [← Nat.succ_mul, sq]
    exact Nat.mul_lt_mul_of_pos_right gap hT
  have size : 2 ^ T + 1 ≤ 2 ^ (T + 1) := by
    rw [pow_succ 2 T, Nat.mul_two]
    exact Nat.add_le_add le_rfl (Nat.two_pow_pos T)
  refine (Nat.mul_le_mul_right _ size).trans ?_
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right Nat.two_pos (by omega)

private theorem window_approximation {strong : Bool} {A T D q : ℕ}
    (room : (2 ^ T + 1) * 2 ^ (A * T) ≤ 2 ^ (T ^ 2))
    (rare : Rare (fun f : Coeff (T ^ 2) D => ¬ SizeWindow strong A T 2 (eval f)) q)
    (hq : 1 ≤ q) :
    ∃ (f : Coeff (T ^ 2) D) (s : ℕ) (P : Program (T ^ 2) s),
      SizeWindow strong A T 2 (eval f) ∧ (if strong then P.IsStrong else P.IsWeak) ∧
      programError (eval f) P ≤ 1 / 4 ∧ 2 ^ T < s ∧ s * 2 ^ (T / A) ≤ 2 ^ (T ^ 2) := by
  obtain ⟨f, hf⟩ := exists_good_of_rare rare hq
  have window := not_not.mp hf
  obtain ⟨s, P, model, error, size⟩ := window.1
  refine ⟨f, s, P, window, model, error.trans_eq (by norm_num), ?_, size⟩
  by_contra! small
  have fits := (Nat.mul_le_mul_right _ (Nat.succ_le_succ small)).trans room
  have lower : (1 - 1 / (2 : ℝ) ^ 2) / 2 ≤ programError (eval f) P :=
    (window.2 0 s P model fits).2
  exact absurd (lower.trans error) (by norm_num)

/-- For cubics on `T²` bits the strong window fails with probability at most `2^(-T³)`.
An approximator in this window with error at most one quarter needs more than `2^T` vertices. -/
theorem strong_window_applied :
    ∃ A T : ℕ, 0 < A ∧ A + 1 < T ∧ (2 ^ T + 1) * 2 ^ (A * T) ≤ 2 ^ (T ^ 2) ∧
      Rare (fun f : Coeff (T ^ 2) 3 => ¬ SizeWindow true A T 2 (eval f)) (T ^ 3) ∧
      ∃ (f : Coeff (T ^ 2) 3) (s : ℕ) (P : Program (T ^ 2) s),
        SizeWindow true A T 2 (eval f) ∧ P.IsStrong ∧ programError (eval f) P ≤ 1 / 4 ∧
        2 ^ T < s ∧ s * 2 ^ (T / A) ≤ 2 ^ (T ^ 2) := by
  obtain ⟨A, N, hA, bound⟩ := strong_window 2 2 le_rfl le_rfl
  obtain ⟨T, gap, large, hT, hi, room⟩ := window_parameters A N
  have rare := bound (T ^ 2) T large hT le_rfl hi
  exact ⟨A, T, hA, gap, room, rare, window_approximation room rare (Nat.pow_pos hT)⟩

/-- For quartics on `T²` bits the weak window fails with probability at most `2^(-T⁴)`.
A weak approximator achieves error at most one quarter while saving `T / A` bits. -/
theorem weak_window_applied :
    ∃ A T : ℕ, 0 < A ∧ A + 1 < T ∧ (2 ^ T + 1) * 2 ^ (A * T) ≤ 2 ^ (T ^ 2) ∧
      Rare (fun f : Coeff (T ^ 2) 4 => ¬ SizeWindow false A T 2 (eval f)) (T ^ 4) ∧
      ∃ (f : Coeff (T ^ 2) 4) (s : ℕ) (P : Program (T ^ 2) s),
        SizeWindow false A T 2 (eval f) ∧ P.IsWeak ∧ programError (eval f) P ≤ 1 / 4 ∧
        2 ^ T < s ∧ s * 2 ^ (T / A) ≤ 2 ^ (T ^ 2) := by
  obtain ⟨A, N, hA, bound⟩ := weak_window 2 2 le_rfl le_rfl
  obtain ⟨T, gap, large, hT, hi, room⟩ := window_parameters A N
  have rare := bound (T ^ 2) T large hT le_rfl hi
  exact ⟨A, T, hA, gap, room, rare, window_approximation room rare (Nat.pow_pos hT)⟩

/-- On twelve bits a three-vertex program and bias one eighth give a budget of one quarter. -/
theorem small_budget_applied :
    1 / (2 : ℝ) ^ 3 + 2 * (3 + 1) * 2 ^ (4 + 2) / 2 ^ 12 ≤ 1 / 4 := by
  have bound := small_budget 12 4 2 3 3 (by decide)
  exact bound.trans_eq (by norm_num)

end PolynomialSums.Examples
