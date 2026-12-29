module

public import Cyc22DigitsLabelCentralFlatJetDuoKeep
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {u v k : F} {N : Keys}

theorem palette_square (h : F) (d : Bool) : powerKey (palette h d) 2 = 5*h^2 := by
  have hi : Function.Injective (fun x : F => x+h) := fun _ _ he => add_right_cancel he
  have hp : (∑ x ∈ colour d, x^2) = 0 := palette_pivot d
  have he (x : F) : (x+h)^2 = x^2 + x*(2*h) + h^2 := by ring
  rw [powerKey,unsignedPower,palette,Finset.sum_image hi.injOn]
  simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,hp,colour_sum,Finset.sum_const,
    colour_size,nsmul_eq_mul]
  norm_num

theorem cut_square (h : u ≠ k) : powerKey (cutSet u k) 2 + k^2 = 5*u^2 := by
  rw [powerKey,unsignedPower,cutSet,Finset.sum_erase_add _ (fun x => x^2) (cut_mark h)]
  exact palette_square u (choiceAt u k)

/-- Two distinct proposed centres cannot fit the same hole,
even when the order of the puncture changes. -/
theorem cut_cross_impossible (hu : u ≠ k) (hv : k ≠ v) : cutSet u k ≠ cutSet k v := by
  intro he
  have hm := cut_mass hu
  have hs := cut_square hu
  rw [he] at hm hs
  have ha : 5*u+v = 5*k+k := by rw [← hm,← cut_mass hv]; ring
  have hb : 5*u^2+v^2 = 5*k^2+k^2 := by rw [← hs,← cut_square hv]; ring
  have hc : v = 6*k-5*u := by
    calc
      v = (5*u+v)-5*u := by ring
      _ = _ := by rw [ha]; ring
  have hn := mul_ne_zero (by decide : (30 : F) ≠ 0) (pow_ne_zero 2 (sub_ne_zero.mpr hu))
  apply hn
  calc
    _ = (5*u^2+v^2)-(5*k^2+k^2) := by rw [hc]; ring
    _ = 0 := sub_eq_zero.mpr hb

/-- Equality with either ordering of the two-endpoint cut. -/
abbrev IsPin (u k : F) (N : Keys) := N = cutSet u k ∨ N = cutSet k u

theorem fixed_hole (hu : u ≠ k) (hv : v ≠ k)
    (hp : IsPin u k N) (hq : IsPin v k N) : u = v := by
  rcases hp with rfl|rfl <;> rcases hq with he|he
  · have h := cut_mass hu
    rw [he] at h
    exact mul_left_cancel₀ (by decide : (5 : F) ≠ 0) (h.symm.trans (cut_mass hv))
  · exact False.elim (cut_cross_impossible hu hv.symm he)
  · exact False.elim (cut_cross_impossible hv hu.symm he.symm)
  have h := cut_mass hu.symm
  rw [he] at h
  exact add_left_cancel (h.trans (cut_mass hv.symm).symm)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
