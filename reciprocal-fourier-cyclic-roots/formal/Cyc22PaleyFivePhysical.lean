module

public import Cyc22PaleyFiveSitesRead
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- No restriction on the overlap X ∩ Y. The minus word may have
more than two sites; deleting one equation only weakens the condition. -/
theorem five_physical {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
    (g : ChannelsAt q X Y C D A B) (hx : X.card = 4) (hy : Y.card = 1)
    (hc : C.card = 3) (hd : 1 < D.card) (hp : Disjoint C D) : False := by
  obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp hy
  obtain ⟨h,hh,x,hx',y,hy',u,hu,v,hv,hs⟩ := five_sites_read hc hd hp
  obtain ⟨t,a,b,c,ha,α,β,γ,he⟩ := five_probe_line q g.left hx h
  have hn : fiveAmp q B h w ≠ 0 := by
    apply g.five_spike
    rw [Finset.card_union_of_disjoint hp,hc,hx]
    omega
  have hh₀ : probe q A h t h = -(fiveAmp q B h w) := by
    rw [g.five_plus t h hh,sub_self,mul_zero,capWave_zero,mul_one]
  have hpos (r : F) (hr : r ∈ C) :
      reverseLine q a b c α β γ (r-h) =
        -fiveAmp q B h w * (capWave q ((w-t)*(r-h))-1) := by
    rw [he r,g.five_plus t r hr,hh₀]
    ring
  have hneg (r : F) (hr : r ∈ D) :
      reverseLine q a b c α β γ (r-h) =
        fiveAmp q B h w * (capWave q ((w-t)*(r-h))+1) := by
    rw [he r,g.five_minus t r hr,hh₀]
    ring
  exact five_nonzero ha hs
    (five_eliminate hn (hpos x hx') (hpos y hy') (hneg u hu) (hneg v hv))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
