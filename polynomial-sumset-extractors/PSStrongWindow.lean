module

public import PolynomialSums
import PSProgramWindow
import PSRare

/-! The strong size window from the exact coordinate construction and correlation bound. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem coordinate_root {d n T : ℕ} (hd : 2 ≤ d) (hT : 1 ≤ T) (hlo : T ^ d ≤ n) :
    ∃ G : ℕ, T ≤ G ∧ G ^ d ≤ d.factorial * n ∧ d.factorial * n < (G + 1) ^ d := by
  let m := d.factorial * n
  have existsGt : ∃ i : ℕ, m < (i + 1) ^ d :=
    ⟨m, (Nat.lt_succ_self m).trans_le (Nat.le_self_pow (by omega) _)⟩
  let G := Nat.find existsGt
  have hi : m < (G + 1) ^ d := Nat.find_spec existsGt
  have hTm := hlo.trans (Nat.le_mul_of_pos_left n (Nat.factorial_pos d))
  have hTG := Nat.le_of_lt_succ (lt_of_pow_lt_pow_left₀ d (Nat.zero_le _) (hTm.trans_lt hi))
  have prev : G - 1 < G := by omega
  have lo : (G - 1 + 1) ^ d ≤ m := le_of_not_gt (Nat.find_min existsGt prev)
  rw [Nat.sub_add_cancel (hT.trans hTG)] at lo
  exact ⟨G, hTG, lo, hi⟩

private theorem coordinate_saving {d n s T G A : ℕ} (hA : 2 * (d + 5) ≤ A)
    (hAT : A ≤ T) (hTG : T ≤ G) (size : s * 2 ^ G ≤ 2 ^ (n + d + 5)) :
    s * 2 ^ (T / A) ≤ 2 ^ n := by
  have half : 2 * (T / A) ≤ T :=
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ A)).trans (Nat.mul_div_le T A)
  have fit : T / A + (d + 5) ≤ G := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (d + 5))
  rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, ← Nat.add_assoc n]
  exact (Nat.mul_le_mul_left s (Nat.pow_le_pow_right Nat.two_pos fit)).trans size

/-- An exact coordinate program gives the upper bound. Taking the zero perturbation
in the strong correlation estimate gives the lower bound at the same root scale. -/
theorem strong_window_of_bounds (lower : StrongCorrelation) (upper : CoordinateProgramUpper)
    (inclusion : CoordinateIsStrong) (budget : SmallBudget) : StrongWindow := by
  intro d b hd _hb
  obtain ⟨C, _, tail⟩ := lower d hd
  obtain ⟨N, build⟩ := upper d hd
  let L := C * (b + 1) + 1
  let A := 2 * (2 * L) + (3 * (b + 1) + 1) + 2 * (d + 5)
  have hCL : C ≤ L := (Nat.le_mul_of_pos_right C (Nat.succ_pos b)).trans (Nat.le_succ _)
  have hA : 2 * (d + 5) ≤ A := Nat.le_add_left _ _
  refine ⟨A, max N (A ^ d), by omega, ?_⟩
  intro n T hn hT hlo hhi
  obtain ⟨hN, large⟩ := max_le_iff.mp hn
  obtain ⟨hAT, room, cost⟩ := window_scale hd hT large hlo hhi
    (Nat.le_add_right (2 * (2 * L) + (3 * (b + 1) + 1)) (2 * (d + 5)))
  let t := L * (T + 1)
  have hLt : L ≤ t := Nat.le_mul_of_pos_right L (Nat.succ_pos _)
  have hfit : t + 2 * (b + 1) + t + (b + 1) + 1 ≤ A * T := by
    rw [Nat.mul_assoc] at cost
    unfold t
    omega
  have rare := tail n t (b + 1) (T ^ (d + 1)) ((Nat.succ_pos _).trans_le hLt) (by omega)
    (window_mul_pow (by omega) hCL hhi.le) ((Nat.le_succ _).trans hLt)
    (window_mul_pow (Nat.succ_pos _) hCL (Nat.pow_le_pow_left (Nat.le_succ T) _))
  obtain ⟨G, hTG, lo, hi⟩ := coordinate_root hd hT hlo
  refine rare_of_imp rare ?_ le_rfl
  intro f fail
  refine ⟨0, fun bound => fail ?_⟩
  have zero (x : V n) : eval (0 : Coeff n d) x = 0 := by simp [eval]
  simp only [zero, add_zero] at bound
  obtain ⟨s, P, coord, computes, size⟩ := build n hN G lo hi f
  refine ⟨⟨s, P, inclusion n s P coord, ?_, coordinate_saving hA hAT hTG size⟩,
    program_window_bounds budget bound hfit⟩
  have perfect : programError (eval f) P = 0 := by
    simp [programError, computes, Nat.card_eq_fintype_card]
  rw [perfect]
  exact div_nonneg zero_le_one (pow_nonneg zero_le_two _)

end PolynomialSums
