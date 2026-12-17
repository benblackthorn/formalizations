module

public import PSSeventhData
import Mathlib.Algebra.CharP.Two
import PSFourier
import PSRare

/-! A nonzero derivative of the seventh-power component has small Walsh sums. -/

public section
noncomputable section
open Classical
namespace PolynomialSums.Seventh

variable {n : ℕ}

private theorem shift_square (p : V n → F) :
    (∑ x, bitSign (p x)) ^ 2 =
      ∑ u, ∑ x, bitSign (p (x + u) + p x) := by
  rw [sq, Finset.mul_sum, Finset.sum_comm (f := fun u x => bitSign (p (x + u) + p x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  symm
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun u => bitSign_add _ _

private theorem vanishes (p : V n → F) (v : V n) (hv : ∀ x, p (x + v) ≠ p x) :
    ∑ x, bitSign (p x) = 0 := by
  have flip (x : V n) : bitSign (p (x + v)) = -bitSign (p x) := by
    have binary : ∀ a b : F, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
    rcases binary _ _ (hv x) with h | h <;> simp [h.1, h.2, bitSign]
  have eq := Equiv.sum_comp (Equiv.addRight v) (fun x => bitSign (p x))
  simp only [Equiv.coe_addRight, flip, Finset.sum_neg_distrib] at eq
  exact neg_eq_self.mp eq

private theorem cancel_twist (g : V n → F) (w u x : V n) (a : V n →ₗ[F] F) (c : F) :
    (g (x + u + w) + g (x + u) + a (x + u) + c) + (g (x + w) + g x + a x + c) =
      second g w u x + a u := by
  rw [map_add]
  calc
    _ = second g w u x + a u + (a x + a x) + (c + c) := by unfold second; ac_rfl
    _ = _ := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]

/-- The square is an integer multiple of the field size. For odd dimensions
this rounds the bound down by a factor of two on the square. -/
private theorem rounded_square (d : ℕ) (z m : ℤ) (hs : z ^ 2 = 2 ^ d * m)
    (hm : m ≤ 16) : z ^ 2 ≤ ((2 : ℤ) ^ (d / 2 + 2)) ^ 2 := by
  have halve (a : ℕ) (h : z ^ 2 = 2 ^ (a + 1) * m) : 2 ∣ z := by
    rw [pow_succ (2 : ℤ) a] at h
    have hmod : z ^ 2 % 2 = 0 := by
      rw [h, mul_right_comm, Int.mul_emod_left]
    rw [sq, Int.mul_emod] at hmod
    by_cases he : z % 2 = 0
    · exact Int.dvd_of_emod_eq_zero he
    rw [show z % 2 = 1 by omega] at hmod
    norm_num at hmod
  match d with
  | 0 =>
    norm_num at hs ⊢
    omega
  | 1 =>
    obtain ⟨y, hy⟩ := halve 0 hs
    norm_num at hs ⊢
    have h : -2 ≤ y ∧ y ≤ 2 := by
      constructor
      · by_contra! he
        have : y ≤ -3 := by omega
        nlinarith
      · by_contra! he
        have : 3 ≤ y := by omega
        nlinarith
    nlinarith
  | a + 2 =>
    obtain ⟨y, rfl⟩ := halve (a + 1) hs
    have hy : y ^ 2 = 2 ^ a * m := by
      rw [pow_add] at hs
      linarith
    have h := rounded_square a y m hy hm
    rw [show (a + 2) / 2 + 2 = a / 2 + 2 + 1 by omega,
      pow_succ (2 : ℤ) (a / 2 + 2), mul_pow, mul_pow]
    linarith

private theorem integral_sign_sum {α : Type} (s : Finset α) (f : α → F) :
    ∃ z : ℤ, (z : ℝ) = ∑ x ∈ s, bitSign (f x) := by
  refine ⟨∑ x ∈ s, if f x = 0 then (1 : ℤ) else -1, ?_⟩
  simp [bitSign]

/-- Squaring and shifting leaves only the at most sixteen constant differences.
An affine twist contributes a constant to each inner sum. -/
theorem derivative_bound {g : V n → F} (h : SmallRadical g) : DerivativeBound g := by
  intro w hw a c
  obtain ⟨B, hB, hconst, hflip⟩ := h w hw
  obtain ⟨z, hz⟩ := integral_sign_sum Finset.univ (fun x => g (x + w) + g x + a x + c)
  obtain ⟨m, hm⟩ := integral_sign_sum B (fun u => second g w u 0 + a u)
  have bound : (m : ℝ) ≤ 16 := by
    rw [hm]
    calc
      _ ≤ ∑ _u ∈ B, (1 : ℝ) := by
        refine Finset.sum_le_sum fun u _ => ?_
        unfold bitSign
        split <;> simp
      _ ≤ 16 := by simpa using (show (B.card : ℝ) ≤ 16 by exact_mod_cast hB)
  have eq : (z : ℝ) ^ 2 = 2 ^ n * (m : ℝ) := by
    rw [hz, shift_square (fun x => g (x + w) + g x + a x + c), hm, Finset.mul_sum]
    simp only [cancel_twist]
    let S (u : V n) := ∑ x : V n, bitSign (second g w u x + a u)
    calc
      ∑ u, S u = ∑ u ∈ B, S u := by
        symm
        refine Finset.sum_subset (Finset.subset_univ B) fun u _ hu => ?_
        obtain ⟨v, hv⟩ := hflip u hu
        exact vanishes (fun x => second g w u x + a u) v fun x =>
          fun he => hv x (add_right_cancel he)
      _ = _ := by
        refine Finset.sum_congr rfl fun u hu => ?_
        simp only [S, hconst u hu, Finset.sum_const, cube_size, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]
  rw [← hz]
  exact_mod_cast rounded_square n z m (by exact_mod_cast eq) (by exact_mod_cast bound)

end PolynomialSums.Seventh
