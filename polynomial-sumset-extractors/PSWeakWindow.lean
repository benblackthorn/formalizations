module

public import PolynomialSums
import PSProgramWindow
import PSRare

/-! The weak size window at the integer root of the input length. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem weak_failure_exponent {d n T C k t : ℕ} (hlo : T ^ d ≤ n)
    (hsize : C * n ≤ t ^ d) (hTk : T ≤ k) :
    C * T ^ (d + 2) ≤ k ^ 2 * t ^ d := by
  rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm _ (T ^ 2)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hTk 2) ((Nat.mul_le_mul_left C hlo).trans hsize)

/-- The weak lower bound at bias exponent `b + 1` and the deterministic construction
at saving `T / A` give the two sides of the weak window. -/
theorem weak_window_of_bounds (lower : WeakProgramLower) (upper : WeakProgramUpper)
    (budget : SmallBudget) : WeakWindow := by
  intro d b hd hb
  obtain ⟨C, _, tail⟩ := lower d hd
  obtain ⟨D, N, hD, build⟩ := upper d b (by omega) (by omega)
  let L := C * 2 ^ (2 * (b + 1)) + 1
  let A := 2 * ((L + 1) * L) + (b + 2) + D
  have hL : 0 < L := Nat.succ_pos _
  have hCL : C * 2 ^ (2 * (b + 1)) ≤ L := Nat.le_succ _
  have hDA : D ≤ A := Nat.le_add_left _ _
  have hA := hD.trans_le hDA
  refine ⟨A, max N (A ^ d), hA, ?_⟩
  intro n T hn hT hlo hhi
  obtain ⟨hN, large⟩ := max_le_iff.mp hn
  obtain ⟨hAT, room, cost⟩ := window_scale hd hT large hlo hhi
    (Nat.le_add_right (2 * ((L + 1) * L) + (b + 2)) D)
  let t := L * (T + 1)
  let k := L * t
  have hfit : k + t + (b + 1) + 1 ≤ A * T := by
    rw [Nat.mul_assoc, Nat.succ_mul] at cost
    exact (Nat.add_assoc (k + t) (b + 1) 1).le.trans cost
  have ht : 1 ≤ t := Nat.mul_pos hL (Nat.succ_pos _)
  have hTk : T ≤ k :=
    (Nat.le_succ T).trans ((Nat.le_mul_of_pos_left _ hL).trans (Nat.le_mul_of_pos_left t hL))
  have hsize : C * 2 ^ (2 * (b + 1)) * n ≤ t ^ d := window_mul_pow (by omega) hCL hhi.le
  have rare := tail n t k (b + 1) (T ^ (d + 2)) (Nat.succ_pos _) ht hsize
    (Nat.mul_le_mul_right t hCL) (by omega) (weak_failure_exponent hlo hsize hTk)
  have saving : D * (T / A) ^ d ≤ n := by
    refine (window_mul_pow (by omega : 1 ≤ d) hDA le_rfl).trans ?_
    exact (Nat.pow_le_pow_left (Nat.mul_div_le T A) d).trans hlo
  refine rare_of_imp rare ?_ le_rfl
  intro f fail bound
  exact fail ⟨build n (T / A) hN (Nat.div_pos hAT hA) saving f,
    program_window_bounds budget bound hfit⟩

end PolynomialSums
