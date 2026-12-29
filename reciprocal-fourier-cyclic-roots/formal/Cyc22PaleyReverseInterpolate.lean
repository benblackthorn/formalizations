module

public import Cyc22PaleyReverseShift

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

private theorem reverse_chord {u v t m n p : F}
    (e : u ≠ v) (hu : (u-t)^2*m + (u-t)*n + p = 0)
    (hv : (v-t)^2*m + (v-t)*n + p = 0) : (u+v-2*t)*m + n = 0 := by
  have h : (u-v)*((u+v-2*t)*m + n) = 0 := by
    calc
      _ = ((u-t)^2*m + (u-t)*n + p) - ((v-t)^2*m + (v-t)*n + p) := by ring
      _ = 0 := by rw [hu,hv,sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr e)

/-- The intercept and the entire linear term remain present in the
three evaluations. The two exact divided differences remove them. -/
theorem reverse_interpolate {D : Keys} (hd : D.card = 3) (t m n p : F)
    (he : ∀ d ∈ D, (d-t)^2*m + (d-t)*n + p = 0) : m = 0 ∧ n = 0 ∧ p = 0 := by
  obtain ⟨u,v,w,huv,huw,hvw,e⟩ := reverse_three hd
  have h₁ := he u (by rw [e]; simp)
  have h₂ := he v (by rw [e]; simp)
  have h₃ := he w (by rw [e]; simp)
  have hx := reverse_chord huv h₁ h₂
  have hy := reverse_chord huw h₁ h₃
  have hz : (v-w)*m = 0 := by
    calc
      _ = ((u+v-2*t)*m+n) - ((u+w-2*t)*m+n) := by ring
      _ = 0 := by rw [hx,hy,sub_self]
  have hm := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hvw)
  have hn : n = 0 := by simpa only [hm,mul_zero,zero_add] using hx
  exact ⟨hm,hn,by simpa only [hm,hn,mul_zero,zero_add] using h₁⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
