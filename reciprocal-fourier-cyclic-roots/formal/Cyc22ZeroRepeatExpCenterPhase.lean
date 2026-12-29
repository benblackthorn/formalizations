module

public import Cyc22ZeroRepeatExpCentering

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Matrix Polynomial
open scoped BigOperators

private theorem exp_product_low {ι : Type*} (s : Finset ι) (a : ι → F) :
    X^9 ∣ (∏ j ∈ s, expPoly8 (a j)) - expPoly8 (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    apply X_pow_dvd_iff.mpr
    intro d hd
    rcases d with _ | d
    · simp [expPoly8_coeff]
    · rw [Polynomial.coeff_sub, Polynomial.coeff_one]
      simp [expPoly8_coeff,hd]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    obtain ⟨Q,hQ⟩ := ih
    obtain ⟨T,hT⟩ := expPoly8_add_congruence (a i) (∑ j ∈ s, a j)
    refine ⟨expPoly8 (a i)*Q+T, ?_⟩
    calc
      _ = expPoly8 (a i) * ((∏ j ∈ s, expPoly8 (a j)) -
            expPoly8 (∑ j ∈ s, a j)) +
          (expPoly8 (a i)*expPoly8 (∑ j ∈ s, a j)-expPoly8 (a i+∑ j ∈ s, a j)) := by ring
      _ = _ := by rw [hQ,hT]; ring

private theorem five_exp_weight (k : Fin 5 → Fin 9) (hk : Function.Injective k) :
    10 ≤ ∑ j, (k j).val := by
  have hset : ∀ s ∈ (Finset.univ : Finset (Fin 9)).powersetCard 5,
      10 ≤ ∑ r ∈ s, r.val := by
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
  have himage : Finset.univ.image k ∈ (Finset.univ : Finset (Fin 9)).powersetCard 5 := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hk]
    simp
  have hd := hset _ himage
  rw [Finset.sum_image hk.injOn] at hd
  exact hd

/-- The F11 centered determinant has actual order ten, independently of
nonvanishing of its leading coefficient. -/
theorem exp8_det_order (z L : Fin 5 → F) : X^10 ∣ (exp8 z L).det := by
  classical
  rw [exp8_det_grouped]
  apply Finset.dvd_sum
  intro k hk
  have hw := five_exp_weight k (Finset.mem_filter.mp hk).2
  simp only [columnPowers, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow X hw) _) _

/-- For the actual zero-sum centered row keys, the column-translation
contribution disappears, while the original long column phase remains
o times the sum of the *original* column keys. -/
theorem centered_det_common_phase (z L : Fin 5 → F) (o m : F)
    (rowCenter : ∑ i, centeredKeys z o i = 0) {d : ℕ} (hd : d < 15) :
    ((exp8 z L).det).coeff d =
      (expPoly8 (o * ∑ j, L j) * (exp8 (centeredKeys z o) (centeredKeys L m)).det).coeff d := by
  classical
  let C₀ := (exp8 (centeredKeys z o) (centeredKeys L m)).det
  let A := ∏ i, expPoly8 (m * centeredKeys z o i)
  let B := ∏ j, expPoly8 (o * L j)
  let U := expPoly8 (o * ∑ j, L j)
  have hleft : (∑ j, m * centeredKeys z o j) = 0 := by
    rw [← Finset.mul_sum, rowCenter, mul_zero]
  have hright : (∑ j, o * L j) = o * ∑ j, L j := by rw [Finset.mul_sum]
  obtain ⟨R,hR⟩ := exp_product_low Finset.univ (fun j => m * centeredKeys z o j)
  obtain ⟨S,hS⟩ := exp_product_low Finset.univ (fun j => o * L j)
  change A - expPoly8 (∑ j, m * centeredKeys z o j) = X^9*R at hR
  change B - expPoly8 (∑ j, o*L j) = X^9*S at hS
  rw [hleft] at hR
  rw [hright] at hS
  have zeroCong : X^9 ∣ expPoly8 (0 : F) - 1 := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    rcases n with _ | n
    · simp [expPoly8_coeff]
    · rw [Polynomial.coeff_sub, Polynomial.coeff_one]
      simp [expPoly8_coeff,hn]
  obtain ⟨Z,hZ⟩ := zeroCong
  have hphase : A*C₀*B-U*C₀ = X^9*(((R+Z)*B+S)*C₀) := by
    change B-U = X^9*S at hS
    calc
      _ = ((A-expPoly8 0)*B+(expPoly8 0-1)*B+(B-U))*C₀ := by ring
      _ = _ := by rw [hR,hZ,hS]; ring
  obtain ⟨D,hD⟩ := exp8_det_order (centeredKeys z o) (centeredKeys L m)
  change C₀ = X^10*D at hD
  have dif : X^19 ∣ A*C₀*B-U*C₀ := by
    refine ⟨((R+Z)*B+S)*D, ?_⟩
    rw [hphase,hD]
    ring
  have df := X_pow_dvd_iff.mp dif d (lt_trans hd (by decide : 15 < 19))
  rw [coeff_sub] at df
  exact (centered_det_with_factors z L o m hd).trans (sub_eq_zero.mp df)

end RF.CyclicRootRoles.At22.ZeroRepeat
