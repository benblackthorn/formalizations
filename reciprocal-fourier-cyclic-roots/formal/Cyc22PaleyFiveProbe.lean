module

public import Cyc22PaleyFiveEliminate
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Amplitude weighted by the wave at the shifted position. -/
@[expose] def fiveAmp (q : C22ProjectiveRoot) (A : Signal) (h i : F) : ℂ :=
  A i * capWave q (h*i)

theorem five_probe_sum {X : Keys} {A : Signal} (q : C22ProjectiveRoot) (hw : Within X A)
    (h t r : F) :
    probe q A h t r =
      ∑ i ∈ X, fiveAmp q A h i * capWave q ((r-h)*(i-t)) := by
  rw [probe,ft_wave,Finset.sum_mul]
  symm
  calc
    _ = ∑ i ∈ X, A i * capWave q (r*i) * capWave q ((h-r)*t) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fiveAmp,mul_assoc,mul_assoc,← capWave_add,← capWave_add,
        show h*i+(r-h)*(i-t) = r*i+(h-r)*t by ring]
    _ = _ := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have he : A i = 0 := by
        by_contra hn
        exact hi (hw i hn)
      rw [he,zero_mul,zero_mul]

theorem five_shift_cancel (t : F) : Function.Injective (fun i : F => i-t) := by
  intro i j e
  simpa only [sub_add_cancel] using congrArg (fun x => x+t) e

/-- Translate at one actual majority tone t and the same plus site h.
No condition on which of the four coefficients are individually zero. -/
theorem five_probe_line {X : Keys} {A : Signal} (q : C22ProjectiveRoot)
    (ha : Within X A) (hx : X.card = 4) (h : F) :
    ∃ t a b c : F, ReverseAxes a b c ∧ ∃ α β γ : ℂ,
      ∀ r, reverseLine q a b c α β γ (r-h) = probe q A h t r - probe q A h t h := by
  obtain ⟨t,i,j,k,hti,htj,htk,hij,hik,hjk,rfl⟩ := Finset.card_eq_four.mp hx
  refine ⟨t,i-t,j-t,k-t,⟨sub_ne_zero.mpr hti.symm,sub_ne_zero.mpr htj.symm,
    sub_ne_zero.mpr htk.symm,fun e => hij (five_shift_cancel t e),
    fun e => hik (five_shift_cancel t e),fun e => hjk (five_shift_cancel t e)⟩,
    fiveAmp q A h i,fiveAmp q A h j,fiveAmp q A h k,?_⟩
  intro r
  have ht : t ∉ ({i,j,k} : Keys) := by simp [hti,htj,htk]
  have hi : i ∉ ({j,k} : Keys) := by simp [hij,hik]
  have hj : j ∉ ({k} : Keys) := by simp [hjk]
  simp only [five_probe_sum q ha,Finset.sum_insert ht,Finset.sum_insert hi,
    Finset.sum_insert hj,Finset.sum_singleton,sub_self,mul_zero,zero_mul,
    capWave_zero,reverseLine,reverseStep]
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
