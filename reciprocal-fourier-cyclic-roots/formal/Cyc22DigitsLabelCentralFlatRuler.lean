module

import Mathlib.Data.Finset.Image
import Mathlib.Data.ZMod.Basic
public import Cyc22DigitsLabelCentralFlatMarkedJoint

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Affine normalization mapping the selected endpoints to zero and one. -/
@[expose] def ruler :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits.Center.localKey

theorem ruler_cancel {a b : F} (h : a ≠ b) (x : F) : (b-a)*ruler a b x = x-a := by
  rw [ruler,C22Digits.Center.localKey,mul_comm,div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)]

theorem ruler_start (a b : F) : ruler a b a = 0 := by rw [ruler,C22Digits.Center.localKey,
    sub_self,zero_div]

theorem ruler_end {a b : F} (h : a ≠ b) : ruler a b b = 1 :=
  div_self (sub_ne_zero.mpr h.symm)

/-- Equivalence given by normalization at two distinct endpoints. -/
@[expose] def rulerEquiv {a b : F} (h : a ≠ b) : F ≃ F where
  toFun := ruler a b
  invFun i := a+(b-a)*i
  left_inv x := by dsimp only; rw [ruler_cancel h]; ring
  right_inv i := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.symm)
    rw [ruler_cancel h]
    ring

theorem ruler_inj {a b : F} (h : a ≠ b) : Function.Injective (ruler a b) :=
  (rulerEquiv h).injective

theorem ruler_reverse {a b : F} (h : a ≠ b) (x : F) :
    ruler b a x = 1 - ruler a b x := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  rw [ruler_cancel h.symm]
  have e := ruler_cancel h x
  calc
    x-b = (b-a)*ruler a b x + (a-b) := by rw [e]; ring
    _ = _ := by ring

/-- Normalized negative singleton keys. The origin is the
hole v; the double u is one. -/
@[expose] def chart (u v : F) (N : Keys) : Keys := N.image (ruler v u)

theorem chart_card {u v : F} (huv : u ≠ v) (N : Keys) :
    (chart u v N).card = N.card :=
  Finset.card_image_of_injective N (ruler_inj huv.symm)

theorem chart_compl {u v : F} (huv : u ≠ v) (N : Keys) :
    chart v u N = (chart u v N).image (fun i => 1-i) := by
  rw [chart,chart,Finset.image_image]
  exact Finset.image_congr fun r _ => ruler_reverse huv.symm r

theorem chart_band {u v : F} {N : Keys} (m : InBand u v N) :
    InBand 1 0 (chart u v N) := by
  refine ⟨⟨one_ne_zero,?_,?_⟩,?_,?_⟩
  · intro he
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp he
    exact m.un (ruler_inj m.apart.symm (he.trans (ruler_end m.apart.symm).symm) ▸ hr)
  · intro he
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp he
    exact m.vn (ruler_inj m.apart.symm (he.trans (ruler_start v u).symm) ▸ hr)
  · rw [chart_card m.apart]
    exact m.lower
  · rw [chart_card m.apart]
    exact m.upper

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
