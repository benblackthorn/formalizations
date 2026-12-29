module

public import BHCataloguePacked
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Signed radix uniqueness for the test outputs. The coefficient at u
is recovered by reducing modulo the next power after all smaller digits
have vanished. This argument does not require a sign convention at zero. -/

public section

namespace BHCatalogue.Packing

/-- Expansion after the seven guard bits between adjacent coordinates are inserted. -/
@[expose] def encode (f : J → Code) : Code := ∑ u, modulus u.val • f u

/-- Both signed components are bounded by the same nonnegative magnitude. -/
@[expose] def Box (n : ℤ) (x : Code) : Prop := |x.1| ≤ n ∧ |x.2| ≤ n

private theorem left_zero (f : J → ℤ) (small : ∀ u, |f u| < 16777216)
    {d : ℕ} (low : modulus d ∣ ∑ u, modulus u.val * f u) (u : J) (lt : u.val < d) :
    f u = 0 := by
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    have div : modulus (u.val + 1) ∣ ∑ v, modulus v.val * f v :=
      dvd_trans (pow_dvd_pow _ lt) low
    have rest : modulus (u.val + 1) ∣ ∑ v ∈ Finset.univ.erase u, modulus v.val * f v := by
      apply Finset.dvd_sum
      intro v hv
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hv) with l | g
      · rw [ih v l (lt_trans l lt), mul_zero]
        exact dvd_zero _
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ g) _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at div
    have block := (dvd_add_left rest).mp div
    rw [modulus, pow_succ, ← modulus] at block
    have nz : modulus u.val ≠ 0 := pow_ne_zero _ (by decide)
    have divides : (16777216 : ℤ) ∣ f u := (mul_dvd_mul_iff_left nz).mp block
    have bound := abs_lt.mp (small u)
    omega

/-- Vanishing modulo the d-th power kills the first d coefficients in both slots. -/
theorem prefix_zero {f : J → Code} (small : ∀ u, Box 8388608 (f u)) {d : ℕ}
    (low : (encode f).1 % modulus d = 0 ∧ (encode f).2 % modulus d = 0)
    (u : J) (lt : u.val < d) : f u = 0 := by
  simp only [encode, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at low
  refine Prod.ext ?_ ?_
  · exact left_zero (fun v => (f v).1) (fun v => lt_of_le_of_lt (small v).1 (by decide))
      (Int.dvd_of_emod_eq_zero low.1) u lt
  · exact left_zero (fun v => (f v).2) (fun v => lt_of_le_of_lt (small v).2 (by decide))
      (Int.dvd_of_emod_eq_zero low.2) u lt

private theorem encode_one (u : J) (s : ℕ) :
    encode (fun v => if u = v then ((s : ℤ), 0) else 0) = (s * modulus u.val, 0) := by
  simp only [encode, smul_ite, smul_zero, Fintype.sum_ite_eq]
  apply Prod.ext
  · exact mul_comm _ _
  · exact mul_zero _

/-- A single nonzero packed reading has exactly one nonzero signed coordinate. -/
theorem one_digit {f : J → Code} (bound : ∀ v, Box 4194304 (f v))
    (u : J) {s : ℕ} (size : s ≤ 65536) (eq : encode f = (s * modulus u.val, 0))
    (v : J) : f v = if u = v then ((s : ℤ), 0) else 0 := by
  let y (w : J) : Code := if u = w then ((s : ℤ), 0) else 0
  have diff : encode (fun w => f w - y w) = 0 := by
    have target : encode y = (s * modulus u.val, 0) := encode_one u s
    rw [show encode (fun w => f w - y w) = encode f - encode y by
      simp only [encode, smul_sub, Finset.sum_sub_distrib], eq, target, sub_self]
  have small (w : J) : Box 8388608 (f w - y w) := by
    have a := abs_le.mp (bound w).1
    have b := abs_le.mp (bound w).2
    unfold Box y
    split <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, abs_le] <;>
      omega
  apply sub_eq_zero.mp
  exact prefix_zero small (d := 49) (by rw [diff]; simp) v v.isLt

end BHCatalogue.Packing
