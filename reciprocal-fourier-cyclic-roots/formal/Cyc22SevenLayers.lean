module

public import Cyc22SevenBoth
public import Cyc22SquareKeys
public import Cyc22SquarePrimeCut

/-!
# From the seven-plus-one relation to its two original parity layers
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Extend the actual majority coefficients by zero, without constraining A off M. -/
@[expose] noncomputable def major (M : Finset F) (A : F → ℂ) : Signal :=
  fun x => if x ∈ M then A x else 0

/-- The singleton is a separate parity layer, even when y ∈ M. -/
@[expose] noncomputable def solo (y : F) (B : ℂ) : Signal :=
  fun x => if x = y then B else 0

/-- The sum on one parity layer in the order of the physical transform. -/
@[expose] noncomputable def layerPrice (q : C22ProjectiveRoot) (A : Signal) (v : F) : ℂ :=
  ∑ x : F, A x * capWave q (v*x)

private theorem major_price (q : C22ProjectiveRoot) (M : Finset F) (A : F → ℂ) (v : F) :
    layerPrice q (major M A) v = ∑ x ∈ M, A x * capWave q (x*v) := by
  calc
    _ = ∑ x ∈ M, major M A x * capWave q (v*x) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      rw [major, ite_eq_right hx, zero_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [major, ite_eq_left hx, mul_comm v x]

private theorem solo_price (q : C22ProjectiveRoot) (y : F) (B : ℂ) (v : F) :
    layerPrice q (solo y B) v = B * capWave q (y*v) := by
  rw [layerPrice, Finset.sum_eq_single y]
  · rw [solo, ite_eq_left rfl, mul_comm v y]
  · intro x _ hx
    rw [solo, ite_eq_right hx, zero_mul]
  · simp

private theorem physical_key (U : Shore) (c : Fin 22) (hc : c ∈ U) :
    c22ActualSiteResidue c ∈ keys U (c22ActualSiteParity c) := by
  rw [mem_keys, site_key]
  exact hc

/-- Inclusion on the original U is sufficient; no assumption on the ordering of U. -/
theorem layers_within (U : Shore) (M : Finset F) (row : F → Fin 22)
    (j : Fin 22) (α : Fin 2) (A : F → ℂ) (B : ℂ)
    (hrow : ∀ x ∈ M, c22ActualSiteParity (row x) = α ∧ c22ActualSiteResidue (row x) = x)
    (hm : ∀ x ∈ M, row x ∈ U) (hj : j ∈ U) :
    Within (keys U α) (major M A) ∧
    Within (keys U (c22ActualSiteParity j)) (solo (c22ActualSiteResidue j) B) := by
  constructor
  · intro x hx
    have hxm : x ∈ M := by
      by_contra hn
      exact hx (by rw [major, ite_eq_right hn])
    have he := physical_key U (row x) (hm x hxm)
    rw [(hrow x hxm).1, (hrow x hxm).2] at he
    exact he
  · intro x hx
    have he : x = c22ActualSiteResidue j := by
      by_contra hn
      exact hx (by rw [solo, ite_eq_right hn])
    rw [he]
    exact physical_key U j hj

/-- A zero in the actual W gives the required layer equation with the actual signs. -/
theorem layer_equation (q : C22ProjectiveRoot) (M : Finset F)
    (row : F → Fin 22) (j : Fin 22) (α : Fin 2) (A : F → ℂ) (B : ℂ)
    (hrow : ∀ x ∈ M, c22ActualSiteParity (row x) = α ∧ c22ActualSiteResidue (row x) = x)
    (W : Shore) (hw : ∀ c ∈ W, entrySum q M row j A B c = 0)
    (t : Fin 2) (v : F) (hv : v ∈ keys W t) :
    (-1 : ℂ)^(α.val*t.val) * layerPrice q (major M A) v +
      (-1 : ℂ)^((c22ActualSiteParity j).val*t.val) *
        layerPrice q (solo (c22ActualSiteResidue j) B) v = 0 := by
  calc
    _ = entrySum q M row j A B (c22ActualSiteAtCRT t v) := by
      rw [major_price, solo_price, Finset.mul_sum, entrySum]
      congr 1
      · apply Finset.sum_congr rfl
        intro x hx
        rw [original_entry, (hrow x hx).1, (hrow x hx).2,
          c22ActualSiteAtCRT_parity, c22ActualSiteAtCRT_residue]
        ring
      · rw [original_entry, c22ActualSiteAtCRT_parity, c22ActualSiteAtCRT_residue]
        ring
    _ = 0 := hw _ (mem_keys.mp hv)

/-- Addition and subtraction correspond to the two literal column parities. -/
theorem layer_add (q : C22ProjectiveRoot) (P Q : Signal) (v : F) :
    ft q (P+Q) v = layerPrice q P v + layerPrice q Q v := by
  rw [ft_wave]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, layerPrice]

/-- The second parity is subtraction, in the order even minus odd. -/
theorem layer_sub (q : C22ProjectiveRoot) (P Q : Signal) (v : F) :
    ft q (P-Q) v = layerPrice q P v - layerPrice q Q v := by
  rw [ft_wave]
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, layerPrice]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
