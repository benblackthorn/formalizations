module

public import Cyc22RestPivot

/-! Actual Fourier coefficients give a nontrivial dependence after division. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

variable {U V : Keys} {a b : F}

/-- Eight complex charges from the integral multipliers and denominators. -/
@[expose] noncomputable def charge (q : C22ProjectiveRoot) (u : IntegralDual U)
    (v : IntegralDual V) (A B : Signal) : Fin 8 → ℂ :=
  oct (-5*(v.D:ℂ)*multiplier q U A 0) (-5*(v.D:ℂ)*multiplier q U A 1)
    (-5*(v.D:ℂ)*multiplier q U A 2) (-5*(v.D:ℂ)*multiplier q U A 3)
    (-5*(v.D:ℂ)*multiplier q U A 4) (-5*(v.D:ℂ)*multiplier q U A 5)
    (u.D*multiplier q V B 0) (u.D*multiplier q V B 1)

theorem charge_live (q : C22ProjectiveRoot) (u : IntegralDual U) (v : IntegralDual V)
    (hu : U.card = 6) (hv : V.card = 3) {A B : Signal}
    (hA : Within U A) (hB : Within V B) (h : ¬ (A = 0 ∧ B = 0)) :
    (u.D : ℂ)*multiplier q V B 2 ≠ 0 ∨ ∃ i, charge q u v A B i ≠ 0 := by
  by_cases he : A = 0
  · obtain ⟨r,hr,hm⟩ := multiplier_live q v hB (fun e => h ⟨he,e⟩)
    have ht := mul_ne_zero (D_ne u) hm
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · exact Or.inr ⟨6,ht⟩
    · exact Or.inr ⟨7,ht⟩
    · exact Or.inl ht
  · obtain ⟨r,hr,hm⟩ := multiplier_live q u hA he
    have ht := mul_ne_zero (mul_ne_zero (by norm_num : (-5:ℂ) ≠ 0) (D_ne v)) hm
    right
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0,ht⟩
    · exact ⟨1,ht⟩
    · exact ⟨2,ht⟩
    · exact ⟨3,ht⟩
    · exact ⟨4,ht⟩
    · exact ⟨5,ht⟩

theorem charge_sum (q : C22ProjectiveRoot) (u : IntegralDual U) (v : IntegralDual V)
    (hu : U.card = 6) (hv : V.card = 3) {A B : Signal}
    (hA : Within U A) (hB : Within V B) (s : Shot a b) :
    (∑ i, atInt (capWave q 1-1) ((board u v a b).body s i)*charge q u v A B i) +
      atInt (capWave q 1-1) ((board u v a b).high s) * (u.D*multiplier q V B 2) =
      -5*(v.D:ℂ)*u.D*(ft q A s.site + s.side*ft q B s.site) := by
  have hh := reconstruct q u hA s.site
  have hk := reconstruct q v hB s.site
  rw [hu] at hh
  rw [hv] at hk
  rw [oct_sum]
  simp only [board,charge,oct, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    map_mul,atInt_C,Int.cast_neg,Int.cast_ofNat]
  symm
  calc
    _ = -5*(v.D:ℂ)*(u.D*ft q A s.site) - 5*(u.D:ℂ)*s.side*(v.D*ft q B s.site) := by ring
    _ = _ := by
      rw [← hh, ← hk]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
