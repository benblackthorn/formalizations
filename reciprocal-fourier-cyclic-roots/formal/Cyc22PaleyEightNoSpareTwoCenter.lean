module

public import Cyc22PaleyEightNoSpareTwoMove

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace TwoCut

open FiveCut FourCut

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}

theorem center_pair (k : Chart) {i j : F} (r : i ≠ j) (s : 2*k.u = i+j) :
    ∃ h : F, h ≠ 0 ∧ pullKeys k.col {i,j} = {-h,h} := by
  refine ⟨k.a*(j-k.u),mul_ne_zero k.unit (sub_ne_zero.mpr ?_),?_⟩
  · intro u
    apply r
    linear_combination -s - 2*u
  have a : k.a*(i-k.u) = -(k.a*(j-k.u)) := by linear_combination -k.a*s
  rw [pullKeys,Finset.image_insert,Finset.image_singleton,Chart.col_back,Chart.col_back,a]

/-- The signed Fourier transfer is applied to the original carriers.
One omitted row selects a nonzero scalar; the common pair determines
the frequency translation. -/
theorem Active.normalize (f : Active q X Y C D A B) :
    ∃ k : Chart, ∃ h : F, Fixed q (pullKeys k.row X) (pullKeys k.row Y)
      (pullKeys k.col C) (pullKeys k.col D) (k.pull q A) (k.pull q B) h := by
  obtain ⟨i,j,n,e⟩ := Finset.card_eq_two.mp f.common
  let y := tot X/4
  obtain ⟨w,hw,a⟩ := f.omitted_pivot y
  let k : Chart := ⟨y,w-y,sub_ne_zero.mpr a,(i+j)/2⟩
  have s : 2*k.u = i+j := mul_div_cancel₀ _ (by decide : (2:F) ≠ 0)
  obtain ⟨h,g,p⟩ := center_pair k n s
  refine ⟨k,h,f.move k,?_,?_,g,?_⟩
  · rw [row_total,f.x,Nat.cast_ofNat]
    change (tot X-4*y)/(w-y) = 0
    rw [show 4*y = tot X from mul_div_cancel₀ _ (by decide : (4:F) ≠ 0),sub_self,zero_div]
  · rw [missing,pull_missing,pull_mem,Chart.row_at]
    change y+(w-y)*1 ∈ missing X Y
    rw [show y+(w-y)*1 = w by ring]
    exact hw
  rw [pull_shared,e,p]

theorem Active.outer (f : Active q X Y C D A B) : (C \ D).card = 4 := by
  have h := Finset.card_sdiff_add_card_inter C D
  rw [f.c,f.common] at h
  omega

theorem Active.inner (f : Active q X Y C D A B) : ∃ t, t ∈ D \ C := by
  have h := Finset.card_sdiff_add_card_inter D C
  rw [Finset.inter_comm,f.d,f.common] at h
  exact Finset.card_pos.mp (by omega)

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
