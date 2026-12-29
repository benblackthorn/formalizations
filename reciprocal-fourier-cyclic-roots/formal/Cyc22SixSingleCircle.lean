module

public import Cyc22SixSingleData

/-! The actual additive character separates residues; its values lie on one circle. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

private theorem wave_nsmul (q : C22ProjectiveRoot) (t : F) (n : ℕ) :
    capWave q ((n : F) * t) = capWave q t ^ n := by
  induction n with
  | zero => simp [capWave_zero]
  | succ n h => rw [Nat.cast_succ, add_mul, one_mul, capWave_add, h, pow_succ]

theorem wave_separates (q : C22ProjectiveRoot) : Function.Injective (capWave q) := by
  intro a b h
  by_contra hn
  have hw : capWave q (a-b) = 1 := by
    apply mul_right_cancel₀ (capWave_ne q b)
    rw [← capWave_add, sub_add_cancel, one_mul, h]
  have hh (r : F) : capWave q (r*(a-b)) = 1 := by
    have h' := wave_nsmul q (a-b) r.val
    rw [ZMod.natCast_zmod_val, hw, one_pow] at h'
    exact h'
  have hsum := capWave_sum q (sub_ne_zero.mpr hn)
  simp_rw [hh] at hsum
  have hcard : Fintype.card F = 11 := ZMod.card 11
  rw [Finset.sum_const, Finset.card_univ, hcard] at hsum
  norm_num at hsum

private theorem squared (q : C22ProjectiveRoot) (t : F) :
    Complex.normSq (capWave q t) = 1 := by
  have hp : capWave q t ^ 11 = 1 := by
    rw [← wave_nsmul, show ((11 : ℕ) : F) = 0 from ZMod.natCast_self 11,
      zero_mul, capWave_zero]
  apply (pow_left_inj₀ (Complex.normSq_nonneg _) zero_le_one
    (show (11 : ℕ) ≠ 0 by decide)).mp
  rw [← map_pow, hp, map_one, one_pow]

/-- Two character values cannot have a third character value as their midpoint. -/
theorem wave_midpoint (q : C22ProjectiveRoot) (u v p : F)
    (h : capWave q u + capWave q v = capWave q p + capWave q p) :
    capWave q u = capWave q v := by
  have hpar (a b : ℂ) : Complex.normSq (a-b) + Complex.normSq (a+b) =
      2 * Complex.normSq a + 2 * Complex.normSq b := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have hd := hpar (capWave q p) (capWave q p)
  rw [sub_self, map_zero, zero_add, squared] at hd
  have ht := hpar (capWave q u) (capWave q v)
  rw [h, hd, squared, squared] at ht
  have hz : Complex.normSq (capWave q u - capWave q v) = 0 :=
    add_right_cancel (ht.trans (zero_add _).symm)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
