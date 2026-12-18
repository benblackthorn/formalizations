module

public import ConductorDescent.Applications.BlockTransform
import Mathlib.Analysis.Complex.Basic

/-!
# Energy equality for a chain of two products

At each nonprincipal frequency the shared coefficient is
nonzero, so cancellation of the products gives equality of the
two outer energies. Their principal energies are zero or one.
Parseval then forces identical block sizes and principal energies.
-/

public section

namespace ConductorDescent

open BinaryOverlap

variable {a L : ℕ} {A : CyclicTime 29 → ℂ} {ω u v w : ℂ}

private theorem cancel_middle {x y z : ℂ} (hy : y ≠ 0) (h : x * star y + y * star z = 0) :
    x * star x = z * star z := by
  have he := eq_neg_of_add_eq_zero_left h
  have hh := congrArg star he
  rw [star_mul, star_star, star_neg, star_mul, star_star] at hh
  apply mul_left_cancel₀ (mul_ne_zero hy (star_ne_zero.mpr hy))
  calc
    _ = x * star y * (y * star x) := by ring
    _ = _ := by rw [he, hh]; ring

theorem principal_block (ω z : ℂ) (ha : IsRow (5 ^ a) A) (hs : rowSum A = -1)
    (hl : 5 ∣ L) : blockValue A L z ω 0 * star (blockValue A L z ω 0) =
      if z = 1 then 1 else 0 := by
  have h : blockValue A L z ω 0 = if z = 1 then -1 else 0 := by
    rw [blockValue, partialSpectrum, physicalBlock, labelBlock, Finset.sum_filter,
      ← sum_at_label ha hs hl z, ← Multiplicative.ofAdd.sum_comp]
    simp only [Function.comp_apply, zero_mul, char_zero, mul_one]
  rw [h]
  split <;> simp

theorem outer_energy (hω : IsPrimitiveRoot ω 29) (ha : IsRow (5 ^ a) A)
    (hv : BlockSize (physicalBlock A L v))
    (hc : ∀ t, edgeLag A L (u, v) t + edgeLag A L (v, w) t = 0)
    (j : ZMod 29) (hj : j ≠ 0) :
    blockValue A L u ω j * star (blockValue A L u ω j) =
      blockValue A L w ω j * star (blockValue A L w ω j) := by
  have hn : ¬ 29 ∣ 5 ^ a :=
    fun hd => (by decide : ¬ 29 ∣ 5) ((by decide : Nat.Prime 29).dvd_of_dvd_pow hd)
  exact cancel_middle (partialSpectrum_ne_zero hω hj ha hn (Finset.card_pos.mp hv.1) hv.2.1)
    (transform_cancellation hω u v w hc j)

theorem outer_sizes (hω : IsPrimitiveRoot ω 29) (ha : IsRow (5 ^ a) A)
    (hs : rowSum A = -1) (hl : 5 ∣ L) (hv : BlockSize (physicalBlock A L v))
    (hc : ∀ t, edgeLag A L (u, v) t + edgeLag A L (v, w) t = 0) :
    (physicalBlock A L u).card = (physicalBlock A L w).card ∧ (u = 1 ↔ w = 1) := by
  let P (z : ℂ) (j : ZMod 29) := blockValue A L z ω j * star (blockValue A L z ω j)
  have hφ (j : ZMod 29) (_ : j ∈ Finset.univ) (hj : j ≠ 0) : P u j - P w j = 0 :=
    sub_eq_zero.mpr (outer_energy hω ha hv hc j hj)
  have he := Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) hφ
  have hn (x) := Complex.norm_eq_one_of_pow_eq_one (ha x) (pow_ne_zero _ (by decide))
  have hp (z : ℂ) : ∑ j, P z j = ((physicalBlock A L z).card : ℂ) * 29 :=
    partial_parseval hω hn _
  rw [Finset.sum_sub_distrib, hp, hp] at he
  unfold P at he
  rw [principal_block ω u ha hs hl, principal_block ω w ha hs hl] at he
  have he' : ((physicalBlock A L u).card : ℤ) * 29 - (physicalBlock A L w).card * 29 =
      (if u = 1 then 1 else 0) - (if w = 1 then 1 else 0) := by
    split_ifs at * <;> exact_mod_cast he
  split_ifs at he' <;> constructor <;> first | omega | tauto

end ConductorDescent
