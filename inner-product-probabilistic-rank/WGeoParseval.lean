module

public import WGeoBase

import WWord

/-! # Parseval identity and Walsh basis on binary words -/

public section
noncomputable section
open Classical OAI.NumberTheory.Transcendence.Tensor

namespace WalshRank.Bridge

private theorem walsh_orth {A : Type} [AddCommGroup A] [Fintype A]
    (b : Walsh A) (i i' : A) :
    (∑ s : A, b.chi s i * b.chi s i') = if i = i' then (Fintype.card A : ℂ) else 0 := by
  have hterm : ∀ s : A, b.chi s i * b.chi s i' = b.chi (i + i') s := fun s => by
    rw [b.add, b.symm i s, b.symm i' s]
  simp only [hterm, b.delta, b.add_eq_zero_iff]

private theorem norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.ofReal_pow, Complex.star_def, Complex.mul_conj']

private theorem parseval1D {A : Type} [AddCommGroup A] [Fintype A]
    (b : Walsh A) (g : A → ℂ) :
    (∑ s : A, ‖∑ i : A, g i * b.chi s i‖ ^ 2) = (Fintype.card A : ℝ) * ∑ i : A, ‖g i‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, norm_sq_eq_mul_star]
  calc
    (∑ s : A, (∑ i : A, g i * b.chi s i) * star (∑ i : A, g i * b.chi s i))
      = ∑ i : A, ∑ i' : A, (g i * star (g i')) * ∑ s : A, b.chi s i * b.chi s i' := by
          simp only [star_sum, star_mul, b.star_eq]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun s _ => by ac_rfl
    _ = (Fintype.card A : ℂ) * ∑ i : A, g i * star (g i) := by
          simp_rw [walsh_orth b]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fintype.sum_eq_single i]
          · simp [mul_comm]
          · intro i' hi'
            simp [Ne.symm hi']

theorem coeff_mass {A : Type} [AddCommGroup A] [Fintype A] (b : Walsh A)
    (M : PhaseMat A) : mass2 (coeff b M) = mass2 M / (Fintype.card A : ℝ)^2 := by
  let N : ℝ := (Fintype.card A : ℝ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let F : PhaseMat A := fun i j => M i j * b.chi i j
  have hcoeff : ∀ s t : A, ‖coeff b M s t‖ ^ 2 =
      ‖∑ j : A, (∑ i : A, F i j * b.chi s i) * b.chi t j‖ ^ 2 / N ^ 4 := by
    intro s t
    have hnum : (∑ i : A, ∑ j : A, M i j * b.chi i j * b.chi s i * b.chi t j) =
        ∑ j : A, (∑ i : A, F i j * b.chi s i) * b.chi t j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
    unfold coeff
    rw [hnum, norm_div, div_pow, norm_pow, Complex.norm_natCast]
    have hpow : ((Fintype.card A : ℝ) ^ 2) ^ 2 = N ^ 4 := by ring
    rw [hpow]
  calc
    mass2 (coeff b M)
      = ∑ s : A, ∑ t : A, ‖∑ j : A, (∑ i : A, F i j * b.chi s i) * b.chi t j‖ ^ 2 / N ^ 4 := by
          unfold mass2
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => hcoeff s t
    _ = (∑ s : A, ∑ t : A, ‖∑ j : A, (∑ i : A, F i j * b.chi s i) * b.chi t j‖ ^ 2) / N ^ 4 := by
          simp only [← Finset.sum_div]
    _ = (∑ s : A, N * ∑ j : A, ‖∑ i : A, F i j * b.chi s i‖ ^ 2) / N ^ 4 := by
          congr 1
          exact Finset.sum_congr rfl fun s _ => parseval1D b (fun j => ∑ i : A, F i j * b.chi s i)
    _ = (N * ∑ j : A, ∑ s : A, ‖∑ i : A, F i j * b.chi s i‖ ^ 2) / N ^ 4 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (N * ∑ j : A, N * ∑ i : A, ‖F i j‖ ^ 2) / N ^ 4 := by
          congr 2
          exact Finset.sum_congr rfl fun j _ => parseval1D b (fun i => F i j)
    _ = (N ^ 2 * mass2 M) / N ^ 4 := by
          rw [← Finset.mul_sum, ← mul_assoc, ← sq, Finset.sum_comm]
          congr 2
          unfold mass2
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [F, norm_mul, b.unit, mul_one]
    _ = mass2 M / N ^ 2 := by
          field_simp [hN]

/-- Walsh pairing of n-bit words given by the binary inner product. -/
@[expose] def wordWalsh (n : ℕ) : Walsh (Word n) where
  chi := fun x y => (walsh x y : ℂ)
  add_self x := by
    funext i
    change x i + x i = 0
    have hcases : ∀ a : ZMod 2, a + a = 0 := by decide
    exact hcases (x i)
  symm x y := by rw [walsh_symm]
  add x y z := by rw [walsh_add, Complex.ofReal_mul]
  unit x y := by
    unfold walsh
    split <;> simp
  star_eq x y := by
    simp
  sq x y := by
    unfold walsh
    split <;> simp
  delta x := by
    by_cases hx : x = 0
    · subst x
      simp [walsh]
    · rw [ite_eq_right hx]
      obtain ⟨j, hj⟩ : ∃ j : Fin n, x j ≠ 0 := by
        by_contra h
        exact hx (funext fun i => not_not.mp (not_exists.mp h i))
      have hbin : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a => by
        fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
      let e : Word n := Pi.single j 1
      have hje : (∑ i, x i * e i) = 1 := by
        rw [Fintype.sum_eq_single j]
        · simp [e, (hbin (x j)).resolve_left hj]
        · intro i hi
          simp [e, Pi.single_eq_of_ne hi]
      have he : (walsh x e : ℂ) = -1 := by
        unfold walsh
        rw [hje]
        simp
      have hadd_right : ∀ y : Word n,
          (walsh x (y + e) : ℂ) = (walsh x y : ℂ) * (walsh x e : ℂ) := by
        intro y
        rw [walsh_add_right, Complex.ofReal_mul]
      have hsum := Equiv.sum_comp (Equiv.addRight e) (fun y => (walsh x y : ℂ))
      change (∑ y : Word n, (walsh x (y + e) : ℂ)) = ∑ y, (walsh x y : ℂ) at hsum
      simp only [hadd_right, he, mul_neg_one, Finset.sum_neg_distrib] at hsum
      exact CharZero.neg_eq_self_iff.mp hsum

theorem cosSq_coeff {n : ℕ} (X : CM n) :
    cosSq X = ‖coeff (wordWalsh n) X 0 0‖^2 / mass2 (coeff (wordWalsh n) X) := by
  let N : ℝ := (Fintype.card (Word n) : ℝ)
  have hcard : Fintype.card (Word n) = 2 ^ n := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hN2 : N ^ 2 = (2 : ℝ) ^ (2 * n) := by
    simp only [N, hcard, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]
  have hN2_ne : N ^ 2 ≠ 0 := by
    rw [hN2]
    exact pow_ne_zero _ two_ne_zero
  have h00 : coeff (wordWalsh n) X 0 0 =
      (∑ x : Word n, ∑ y : Word n, (walsh x y : ℂ) * X x y) / (Fintype.card (Word n) : ℂ) ^ 2 := by
    unfold coeff
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [(wordWalsh n).chi_zero_left, (wordWalsh n).chi_zero_left, mul_one, mul_one]
    exact mul_comm (X x y) (walsh x y : ℂ)
  rw [coeff_mass (wordWalsh n) X, h00, norm_div, div_pow, norm_pow, Complex.norm_natCast]
  change cosSq X =
    (‖∑ x : Word n, ∑ y : Word n, (walsh x y : ℂ) * X x y‖ ^ 2 / (N ^ 2) ^ 2) / (energy X / N ^ 2)
  unfold cosSq
  rw [div_div_div_eq, ← hN2]
  have hden : (N ^ 2) ^ 2 * energy X = (N ^ 2 * energy X) * N ^ 2 := by ring
  rw [hden, mul_div_mul_right _ _ hN2_ne]

end WalshRank.Bridge
