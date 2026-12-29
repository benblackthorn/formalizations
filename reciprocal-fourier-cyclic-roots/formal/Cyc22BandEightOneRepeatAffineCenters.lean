module

public import Cyc22BandEightOneRepeatPhysicalGrades11And12

import Mathlib.Algebra.BigOperators.Fin

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

open scoped BigOperators Polynomial
open Polynomial
open RF.CyclicRootRoles.At22.ZeroRepeat
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight

private theorem six_inverse : (6 : K)⁻¹ = -(5 : K)⁻¹ := by
  rw [show (6 : K) = -5 by decide, inv_neg]

/-- Centered quadratic contribution to the actual cleared-W term.
The omitted long key is v, not the repeat h. -/
def oneRepeatCenteredQuadratic (p₂ eH m l r h v : K) : K :=
  (-p₂/2)*(eH-(2/5)*(v-m)^2) + ((r-l)/2)^2*(v-h)^2/6

/-- Receiver for the two actual W terms. The sole unbound coefficient readback
is at grade 13; grades 11 and 12 are tied to the existing native leaf.
No common reflection, symmetric row or nested support hypothesis is used. -/
theorem oneRepeat_affine_centers_of_W_grade13
    (Z : Fin 5 → K) (H : Fin 4 → K) (l r h v₀ v₁ sumX eH : K)
    (hZ : Function.Injective Z) (hH : Function.Injective H)
    (hv₀ : ∀ i, H i ≠ v₀) (hv₁ : ∀ i, H i ≠ v₁)
    (hy : l ≠ r) (h₀ : v₀ ≠ h) (h₁ : v₁ ≠ h) (hv : v₀ ≠ v₁)
    (sumComplement : (∑ i,Z i) = -sumX)
    (zeros :
      let P := oneRepeatExpMainTermW Z H l r h v₀+oneRepeatExpMainTermW Z H l r h v₁
      P.coeff 11 = 0 ∧ P.coeff 12 = 0 ∧ P.coeff 13 = 0)
    (read13 : ∀ v ∈ ({v₀,v₁} : Finset K),
      let P := oneRepeatExpMainTermW Z H l r h v
      let p₂ := ∑ i,(Z i-(l+r)/2)^2
      let m := (∑ i,H i)/4
      let S := 200-oneRepeatMixedCoefficient (∑ i,Z i) (l+r) (∑ i,H i) h v
      P.coeff 13 = P.coeff 11*(S^2/2+oneRepeatCenteredQuadratic p₂ eH m l r h v)) :
    let c := (v₀+v₁)/2
    let m := (∑ i,H i)/4
    let p₂ := ∑ i,(Z i-(l+r)/2)^2
    p₂*(m-c) = ((r-l)/2)^2*(h-c) := by
  let P (v : K) := oneRepeatExpMainTermW Z H l r h v
  let p₂ : K := ∑ i,(Z i-(l+r)/2)^2
  let m : K := (∑ i,H i)/4
  let S (v : K) : K :=
    200-oneRepeatMixedCoefficient (∑ i,Z i) (l+r) (∑ i,H i) h v
  let Q (v : K) := oneRepeatCenteredQuadratic p₂ eH m l r h v
  obtain ⟨z11,z12,z13⟩ := zeros
  have mean := oneRepeat_mean_of_W_main_low_zeros Z H l r h v₀ v₁ sumX hZ hH
    hv₀ hv₁ hy h₀ h₁ hv sumComplement ⟨z11,z12⟩
  have hsum : (∑ i,Z i) = 5*((l+r)/2) := by
    rw [sumComplement,← mean]
    have h6 := six_inverse
    simp only [div_eq_mul_inv,h6]
    have h5 : (5 : K)*(5 : K)⁻¹ = 1 := mul_inv_cancel₀ (by decide)
    linear_combination sumX*h5
  have sameS : S v₀ = S v₁ := by
    dsimp only [S]
    unfold oneRepeatMixedCoefficient
    rw [hsum]
    field_simp [(by decide : (2:K) ≠ 0), (by decide : (5:K) ≠ 0)]; ring
  have nz : (P v₀).coeff 11 ≠ 0 := by
    have t := oneRepeat_exp_main_W_grade11_12 Z H l r h v₀ hZ hH hv₀ hy h₀
    change (oneRepeatExpMainTermW Z H l r h v₀).coeff 11 ≠ 0
    rw [t.2.1]
    exact t.1
  change (P v₀ + P v₁).coeff 11 = 0 at z11
  rw [coeff_add] at z11
  have opp : (P v₁).coeff 11 = -(P v₀).coeff 11 := by
    linear_combination z11
  have g₀ : (P v₀).coeff 13 = (P v₀).coeff 11*(S v₀^2/2+Q v₀) :=
    read13 v₀ (by simp)
  have g₁ : (P v₁).coeff 13 = (P v₁).coeff 11*(S v₁^2/2+Q v₁) :=
    read13 v₁ (by simp)
  change (P v₀ + P v₁).coeff 13 = 0 at z13
  rw [coeff_add,g₀,g₁,opp,← sameS] at z13
  have hq : Q v₀ = Q v₁ := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (P v₀).coeff 11*(Q v₀-Q v₁)=0 by
      linear_combination z13)).resolve_left nz
  change p₂*(m-(v₀+v₁)/2) = ((r-l)/2)^2*(h-(v₀+v₁)/2)
  apply sub_eq_zero.mp
  have factor :
      Q v₀-Q v₁ = (-(2/5 : K))*(v₀-v₁)*
        (p₂*(m-(v₀+v₁)/2)-((r-l)/2)^2*(h-(v₀+v₁)/2)) := by
    dsimp only [Q]
    unfold oneRepeatCenteredQuadratic
    rw [show (6 : K) = -5 by decide]
    field_simp [(by decide : (2:K) ≠ 0), (by decide : (5:K) ≠ 0)]; ring
  rw [hq,sub_self] at factor
  exact (mul_eq_zero.mp factor.symm).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (by decide) (by decide))) (sub_ne_zero.mpr hv))

private theorem centeredE2_of_sum_zero (x : Fin 5 → K) (h : ∑ i,x i = 0) :
    centeredE2 x = -(∑ i,(x i)^2)/2 := by
  apply (eq_div_iff (by decide : (2 : K) ≠ 0)).mpr
  have hh := congrArg (fun a : K => a^2) h
  simp only [centeredE2, Fin.sum_univ_five] at hh ⊢
  linear_combination hh

private theorem oneRepeat_long_centered_e2 (H : Fin 4 → K) (v : K) :
    let L := oneRepeatLongKeys H v
    let m := (∑ i,H i)/4
    centeredE2 (centeredKeys L ((∑ i,L i)/5)) =
      -(∑ i,(H i-m)^2)/2-(2/5)*(v-m)^2 := by
  let L := oneRepeatLongKeys H v
  let m := (∑ i,H i)/4
  have lsum : (∑ i,L i)=(∑ i,H i)+v := by
    rw [Fin.sum_univ_castSucc]
    simp only [L,oneRepeatLongKeys,Fin.lastCases_last,Fin.lastCases_castSucc]
  have hl : (∑ i,centeredKeys L ((∑ i,L i)/5) i)=0 := by
    simp only [centeredKeys,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp [(by decide : (2:K) ≠ 0), (by decide : (5:K) ≠ 0)]; ring
  dsimp only
  rw [centeredE2_of_sum_zero _ hl]
  simp only [centeredKeys]
  rw [lsum,Fin.sum_univ_castSucc]
  simp only [L,oneRepeatLongKeys,Fin.lastCases_last,Fin.lastCases_castSucc]
  simp only [Fin.sum_univ_four]
  field_simp [(by decide : (2:K) ≠ 0), (by decide : (4:K) ≠ 0),
    (by decide : (5:K) ≠ 0)]; ring

/-- Closed readback of the coefficient guard used by the previous receiver.
The four-node second moment is tied to the actual H listing, and Z is
recentered at the proven common mean. -/
theorem oneRepeat_affine_centers_of_actual_W_low_zeros
    (Z : Fin 5 → K) (H : Fin 4 → K) (l r h v₀ v₁ sumX : K)
    (hZ : Function.Injective Z) (hH : Function.Injective H)
    (hv₀ : ∀ i, H i ≠ v₀) (hv₁ : ∀ i, H i ≠ v₁)
    (hy : l ≠ r) (h₀ : v₀ ≠ h) (h₁ : v₁ ≠ h) (hv : v₀ ≠ v₁)
    (sumComplement : (∑ i,Z i) = -sumX)
    (zeros :
      let P := oneRepeatExpMainTermW Z H l r h v₀+oneRepeatExpMainTermW Z H l r h v₁
      P.coeff 11 = 0 ∧ P.coeff 12 = 0 ∧ P.coeff 13 = 0) :
    let c := (v₀+v₁)/2
    let m := (∑ i,H i)/4
    let p₂ := ∑ i,(Z i-(l+r)/2)^2
    p₂*(m-c) = ((r-l)/2)^2*(h-c) := by
  let m := (∑ i,H i)/4
  let eH := -(∑ i,(H i-m)^2)/2
  have mean := oneRepeat_mean_of_W_main_low_zeros Z H l r h v₀ v₁ sumX hZ hH
    hv₀ hv₁ hy h₀ h₁ hv sumComplement ⟨zeros.1,zeros.2.1⟩
  have zmean : (∑ i,Z i)/5 = (l+r)/2 := by
    rw [sumComplement,← mean]
    simp only [div_eq_mul_inv, six_inverse]
    ring
  have zsum : (∑ i,centeredKeys Z ((l+r)/2) i)=0 := by
    rw [← zmean]
    simp only [centeredKeys,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp [(by decide : (2:K) ≠ 0), (by decide : (5:K) ≠ 0)]; ring
  apply oneRepeat_affine_centers_of_W_grade13 Z H l r h v₀ v₁ sumX eH hZ hH
    hv₀ hv₁ hy h₀ h₁ hv sumComplement zeros
  intro v _
  dsimp only
  rw [oneRepeat_exp_main_W_grade13,zmean,centeredE2_of_sum_zero _ zsum,
    oneRepeat_long_centered_e2]
  simp only [centeredKeys,oneRepeatCenteredQuadratic,eH,m]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
