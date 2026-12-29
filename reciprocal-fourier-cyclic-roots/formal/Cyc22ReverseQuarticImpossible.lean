module

public import Cyc22ReverseQuarticTwins
public import Cyc22ReverseQuarticCoefficients
import Mathlib.Data.Finset.Card

/-! Restricted contradiction on the actual chart and four jet laws. No count is assumed. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence (root_product_zero)

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem impossible {R S C D : Keys} {p : F} (c : Chart R S C D)
    (h : Forcing (R ∪ S)ᶜ (S.erase 0) D p) : False := by
  obtain ⟨m,hmx,hms,hmh⟩ := Quartic.common_mean c h
  obtain ⟨a,b,f,g,hf,hg⟩ := Quartic.twins c h hmx hms
  obtain ⟨u,v,hk⟩ := Quartic.three_form c.holes hmh
  have eq (t : F) : (t^4+a*t^2+b*t+f)*(t^4+a*t^2+b*t+g)*(t^3+u*t+v) = 0 := by
    rw [← hf t, ← hg t, ← hk t]
    exact Quartic.field_product c (t+m)
  obtain ⟨hu,hv⟩ := Quartic.cubic_collapses eq
  have hs : (R ∪ S)ᶜ ⊆ ({m} : Keys) := by
    intro x hx
    have he := hk (x-m)
    rw [sub_add_cancel, root_product_zero hx, hu, hv, zero_mul, add_zero, add_zero] at he
    apply Finset.mem_singleton.mpr
    by_contra hn
    exact pow_ne_zero 3 (sub_ne_zero.mpr hn) he.symm
  have hle := Finset.card_le_card hs
  rw [c.holes, Finset.card_singleton] at hle
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
end
