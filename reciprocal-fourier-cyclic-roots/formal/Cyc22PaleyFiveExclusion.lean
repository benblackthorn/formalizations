module

public import Cyc22PaleyFiveTables

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem five_column_exclusion {x y u v : F} (hs : FiveSites x y u v)
    (hc : 3*(u+v) = 2*(x+y)) (he : v*(v-x)*(v-y) = u*(u-x)*(u-y)) : False := by
  have ha : ReverseAxes x u v :=
    ⟨hs.first.nz₁,hs.first.nz₃,hs.second.nz₃,hs.first.ac,hs.second.ac,hs.uv⟩
  have hq : (v-u) * (u^2+u*v+v^2-(x+y)*(u+v)+x*y) = 0 := by
    linear_combination he
  have hr := (mul_eq_zero.mp hq).resolve_left (sub_ne_zero.mpr hs.uv.symm)
  have ht : u^2+4*u*v+v^2-3*x*(u+v)+2*x^2 = 0 := by
    linear_combination (u+v-x)*hc - 2*hr
  have g := five_scale ha
  have hm := five_scale hs.first
  have h₁ : 3*(x⁻¹*u+x⁻¹*v) = 2*(1+x⁻¹*y) := by
    rw [← inv_mul_cancel₀ ha.nz₁]
    linear_combination x⁻¹ * hc
  have hn : (2 : F) ≠ 0 := by decide
  apply five_column_table _ _ g.nz₂ g.nz₃ g.ab g.ac g.bc
  · intro h
    apply hm.nz₂
    apply mul_left_cancel₀ hn
    linear_combination h - h₁
  · intro h
    apply hm.ab
    apply mul_left_cancel₀ hn
    linear_combination h₁ - h
  · calc
      _ = (x⁻¹)^2*(u^2+4*u*v+v^2-3*x*(u+v)+2*x^2) := by
        have hs' := inv_mul_cancel₀ ha.nz₁
        linear_combination (3*(x⁻¹*u+x⁻¹*v)-2*(x⁻¹*x+1)) * hs'
      _ = 0 := by rw [ht,mul_zero]

theorem five_nonzero {q : C22ProjectiveRoot} {l x y u v a b c : F}
    (ha : ReverseAxes a b c) (hs : FiveSites x y u v) :
    fivePatch (capWave q) l x y u v a b c ≠ 0 := by
  intro hz
  rcases five_alternative ha hs hz with he|he
  · exact five_row_exclusion ha (five_centre ha hs hz) he
  · exact five_column_exclusion hs he (five_cubic ha hs hz)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
