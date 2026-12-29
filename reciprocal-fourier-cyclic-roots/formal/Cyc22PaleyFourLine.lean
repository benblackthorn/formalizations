module

public import Cyc22PaleyFourForce
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Linear combination of the two reverse-wave differences. -/
@[expose] def fourLine (q : C22ProjectiveRoot) (a b : F) (α β : ℂ) (i : F) : ℂ :=
  α * reverseStep q i a + β * reverseStep q i b

theorem four_eliminate {q : C22ProjectiveRoot} {a b l x u v : F} {α β δ : ℂ}
    (hn : δ ≠ 0) (hx : fourLine q a b α β x = -δ*(capWave q (l*x)-1))
    (hu : fourLine q a b α β u = δ*(capWave q (l*u)+1))
    (hv : fourLine q a b α β v = δ*(capWave q (l*v)+1)) :
    fourPatch (capWave q) l x u v a b = 0 := by
  let d (i j : F) := reverseStep q i a * reverseStep q j b -
    reverseStep q i b * reverseStep q j a
  have h : fourLine q a b α β x * d u v - fourLine q a b α β u * d x v +
      fourLine q a b α β v * d x u = 0 := by
    unfold fourLine d
    ring
  rw [hx,hu,hv] at h
  unfold d at h
  apply mul_left_cancel₀ hn
  simp only [fourPatch,four_minor_phase,capWave_zero,mul_zero]
  linear_combination -h

theorem four_probe_line {q : C22ProjectiveRoot} {t i j : F} {A : Signal}
    (hw : Within {t,i,j} A) (hi : t ≠ i) (hj : t ≠ j) (hij : i ≠ j) (h r : F) :
    fourLine q (i-t) (j-t) (fiveAmp q A h i) (fiveAmp q A h j) (r-h) =
      probe q A h t r - probe q A h t h := by
  have ht : t ∉ ({i,j} : Keys) := by simp [hi,hj]
  have hk : i ∉ ({j} : Keys) := by simp [hij]
  simp only [five_probe_sum q hw,Finset.sum_insert ht,Finset.sum_insert hk,
    Finset.sum_singleton,sub_self,mul_zero,zero_mul,capWave_zero,fourLine,reverseStep]
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
