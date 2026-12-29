module

public import Cyc22ZeroRepeatIntegralCorrectionRemainder
public import Cyc22ZeroRepeatPhysicalMainLaplace

import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Matrix Polynomial
open scoped BigOperators

private theorem five_degree (k : Fin 5 → Fin 11) (hk : Function.Injective k) :
    10 ≤ ∑ j, (k j).val := by
  have hset : ∀ s ∈ (Finset.univ : Finset (Fin 11)).powersetCard 5,
      10 ≤ ∑ i ∈ s, i.val := by
    intro s hs
    have hc := (Finset.mem_powersetCard.mp hs).2
    let e := s.orderEmbOfFin hc
    have he : (∑ i, (e i).val) = ∑ i ∈ s, i.val := by
      calc
        _ = ∑ a ∈ Finset.univ.image e, a.val :=
          (Finset.sum_image e.injective.injOn).symm
        _ = _ := by rw [Finset.image_orderEmbOfFin_univ]
    rw [← he]
    have h (i j : Fin 5) (hij : i < j) : (e i).val < (e j).val := e.strictMono hij
    have h1 := h 0 1 (by decide)
    have h2 := h 1 2 (by decide)
    have h3 := h 2 3 (by decide)
    have h4 := h 3 4 (by decide)
    rw [show (∑ i, (e i).val) =
      (e 0).val + (e 1).val + (e 2).val + (e 3).val + (e 4).val by
      simp [Fin.sum_univ_succ, add_assoc]]
    omega
  have hm : (Finset.univ.image k) ∈ (Finset.univ : Finset (Fin 11)).powersetCard 5 := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hk]
    simp
  have bound := hset _ hm
  rw [Finset.sum_image hk.injOn] at bound
  exact bound

private theorem selected_order
    (T D : Matrix (Fin 5) (Fin 11) ℤ[X]) (Tfactor : ∀ i j, T i j = (D i j)*X^j.val)
    (k : Fin 5 → Fin 11) (hk : Function.Injective k) :
    X^10 ∣ (T.submatrix id k).det := by
  let A : Matrix (Fin 5) (Fin 5) ℤ[X] := D.submatrix id k
  have factor : T.submatrix id k = A * Matrix.diagonal (fun j => X^(k j).val) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal]
    exact Tfactor i (k j)
  rw [factor, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (five_degree k hk)) _

/-- Long column of integral powers at products of the site representatives. -/
@[expose] noncomputable def integralLong (S : ℤ[X]) (z : Fin 5 → Fin 11)
  (n : Fin 11) : Fin 5 → ℤ[X] :=
  fun i => S^((z i).val*n.val)

/-- The true five-column long alternant starts at order 10 even over ℤ.
Distinct low exponents are enforced by alternating columns, not by division. -/
theorem integral_long_order (S : ℤ[X]) (hS : S.eval 0 = 1)
    (z L : Fin 5 → Fin 11) :
    X^10 ∣ Matrix.det (fun i j => integralLong S z (L j) i : Matrix (Fin 5) (Fin 5) ℤ[X]) := by
  classical
  let T : Matrix (Fin 5) (Fin 11) ℤ[X] := fun i j => (S^(z i).val-1)^j.val
  let W : Matrix (Fin 11) (Fin 5) ℤ[X] :=
    fun j k => ((L k).val.choose j.val : ℕ)
  have factor :
      (fun i j => integralLong S z (L j) i : Matrix (Fin 5) (Fin 5) ℤ[X]) = T * W := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    change S^((z i).val*(L j).val) =
      ∑ d : Fin 11, (S^(z i).val-1)^d.val * (((L j).val.choose d.val : ℕ) : ℤ[X])
    rw [pow_mul, Fin.sum_univ_eq_sum_range (fun d =>
      (S^(z i).val-1)^d * (( (L j).val.choose d : ℕ) : ℤ[X]))]
    let u := S^(z i).val-1
    change (S^(z i).val)^(L j).val =
      ∑ d ∈ Finset.range 11, u^d * (((L j).val.choose d : ℕ) : ℤ[X])
    calc
      _ = (u+1)^(L j).val := by dsimp [u]; rw [sub_add_cancel]
      _ = ∑ d ∈ Finset.range ((L j).val+1), u^d * (((L j).val.choose d : ℕ) : ℤ[X]) := by
        rw [add_pow]
        simp only [one_pow, mul_one]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt (L j).isLt))
        intro d _ hd
        have bad : (L j).val < d := by
          have h : ¬ d < (L j).val+1 := fun e => hd (Finset.mem_range.mpr e)
          omega
        rw [Nat.choose_eq_zero_of_lt bad, Nat.cast_zero, mul_zero]
  have one (i : Fin 5) : X ∣ S^(z i).val - 1 := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    simp [hS]
  choose E hE using one
  let D : Matrix (Fin 5) (Fin 11) ℤ[X] := fun i j => (E i)^j.val
  have tf (i : Fin 5) (j : Fin 11) : T i j = D i j * X^j.val := by
    dsimp [T, D]
    rw [hE i, mul_pow, mul_comm]
  rw [factor, rectangular_det_injective]
  apply Finset.dvd_sum
  intro k hk
  simp only [Finset.mem_filter] at hk
  exact dvd_mul_of_dvd_left (selected_order T D tf k hk.2) _

private noncomputable def integralShortWeight (S : ℤ[X]) (y n : Fin 11) : ℤ[X] :=
  2*S^(100-y.val*n.val)

private theorem integral_short_bracket_order (S : ℤ[X]) (hS : S.eval 0 = 1)
    (y₁ y₂ i j : Fin 11) :
    X ∣ integralShortWeight S y₁ i * integralShortWeight S y₂ j -
      integralShortWeight S y₁ j * integralShortWeight S y₂ i := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero]
  simp [integralShortWeight, hS]

/-- Actual main matrix starts at order 11: each original paired term contains
its integral long alternant and the first-order ordered short bracket. -/
theorem integral_main_order (S : ℤ[X]) (hS : S.eval 0 = 1)
    (z : Fin 5 → Fin 11) (H N : Fin 3 → Fin 11) (hn : Function.Injective N)
    (y₁ y₂ : Fin 11) :
    X^11 ∣ (actualFiveMainColumns S z H (Finset.univ.image N) y₁ y₂).det := by
  classical
  let Long := integralLong S z
  let A := fun i => integralShortWeight S y₁ (N i)
  let B := fun i => integralShortWeight S y₂ (N i)
  have cols :
      actualFiveMainColumns S z H (Finset.univ.image N) y₁ y₂ =
        borderThree (Long ∘ H) (A 0 • Long (N 0) + A 1 • Long (N 1) + A 2 • Long (N 2))
          (B 0 • Long (N 0) + B 1 • Long (N 1) + B 2 • Long (N 2)) := by
    apply Matrix.ext
    intro i j
    fin_cases j
    · rfl
    · rfl
    · rfl
    · change (∑ v ∈ Finset.univ.image N, integralShortWeight S y₁ v * Long v i) = _
      rw [Finset.sum_image hn.injOn, Fin.sum_univ_three]
      rfl
    · change (∑ v ∈ Finset.univ.image N, integralShortWeight S y₂ v * Long v i) = _
      rw [Finset.sum_image hn.injOn, Fin.sum_univ_three]
      rfl
  rw [cols, det_border_weighted_three (Long ∘ H) (fun j => Long (N j)) A B]
  have pair (i j : Fin 3) :
      X^11 ∣ (A i * B j - A j * B i) * (borderThree (Long ∘ H) (Long (N i)) (Long (N j))).det := by
    let L : Fin 5 → Fin 11 := ![H 0, H 1, H 2, N i, N j]
    have same :
        borderThree (Long ∘ H) (Long (N i)) (Long (N j)) =
          (fun r c => integralLong S z (L c) r : Matrix (Fin 5) (Fin 5) ℤ[X]) := by
      apply Matrix.ext
      intro r c
      fin_cases c <;> rfl
    obtain ⟨a, ha⟩ := integral_short_bracket_order S hS y₁ y₂ (N i) (N j)
    obtain ⟨b, hb⟩ := integral_long_order S hS z L
    change A i * B j - A j * B i = X * a at ha
    rw [same, ha, hb]
    refine ⟨a*b, ?_⟩
    ring
  exact dvd_add (dvd_add (pair 0 1) (pair 0 2)) (pair 1 2)

/-- The raw corrected determinant in original tags has its first eleven
translated coefficients zero, integrally. -/
theorem correctedFive_taylor_order (z : Fin 5 → Fin 11) (hz : Function.Injective z)
    (H N : Fin 3 → Fin 11) (hn : Function.Injective N) (y₁ y₂ : Fin 11) :
    X^11 ∣ taylor 1 (integralCorrectedFive z H (Finset.univ.image N) y₁ y₂).det := by
  let S : ℤ[X] := X + C 1
  have hS : S.eval 0 = 1 := by simp [S]
  rw [taylor_apply]
  change X^11 ∣ (integralCorrectedFive z H (Finset.univ.image N) y₁ y₂).det.comp S
  obtain ⟨T,hT⟩ :=
    integralCorrectedFive_det_comp S hS z hz H (Finset.univ.image N) y₁ y₂
  rw [hT]
  apply dvd_add (integral_main_order S hS z H N hn y₁ y₂)
  exact dvd_mul_of_dvd_left (pow_dvd_pow X (by decide : 11 ≤ 16)) _

/-- Undo the translation, retaining an integral quotient. This is exactly the
factorization expected by the cyclotomic normalized-grade theorem. -/
theorem correctedFive_factor (z : Fin 5 → Fin 11) (hz : Function.Injective z)
    (H N : Fin 3 → Fin 11) (hn : Function.Injective N) (y₁ y₂ : Fin 11) :
    ∃ R : ℤ[X], (integralCorrectedFive z H (Finset.univ.image N) y₁ y₂).det =
      (X-1)^11 * R := by
  obtain ⟨T,hT⟩ := correctedFive_taylor_order z hz H N hn y₁ y₂
  refine ⟨taylor (-1) T, ?_⟩
  have h := congrArg (fun p : ℤ[X] => taylor (-1) p) hT
  change taylor (-1) (taylor 1 (integralCorrectedFive z H (Finset.univ.image N) y₁ y₂).det)
    = taylor (-1) (X^11 * T) at h
  rw [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul, taylor_pow, taylor_X] at h
  simpa only [C_neg, C_1, sub_eq_add_neg] using h

end RF.CyclicRootRoles.At22.ZeroRepeat
