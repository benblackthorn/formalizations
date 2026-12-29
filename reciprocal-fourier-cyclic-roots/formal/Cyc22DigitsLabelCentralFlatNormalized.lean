module

public import Cyc22DigitsLabelCentralFlatPhase
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem recolour (N : Keys) (M A : Signal) :
    (∑ r : F, tint N M r * A r) = (∑ r : F, M r * A r) - 2*∑ r ∈ N, M r * A r := by
  have hc (r : F) : tint N M r * A r =
      M r * A r - 2*(if r ∈ N then M r*A r else 0) := by
    by_cases h : r ∈ N
    · rw [tint,ite_eq_left h,ite_eq_left h]
      ring
    · rw [tint,ite_eq_right h,ite_eq_right h]
      ring
  have hf : Finset.univ.filter (fun r => r ∈ N) = N := by ext r; simp
  simp only [hc,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter,hf]

variable (q : C22ProjectiveRoot) {u v y z : F}

theorem normalized_request (huv : u ≠ v) (hyz : y ≠ z) (N : Keys) (x : F) :
    request q N u v y z x =
      capWave q ((v-u)*y) *
        priceAt q (spacing u v y z) (stencil (chart u v N) (ruler y z x)) := by
  let g := viewAt q (spacing u v y z) (ruler y z x)
  have hf : (∑ r : F, g (ruler v u r)) = ∑ a : F, g a :=
    Equiv.sum_comp (rulerEquiv huv.symm) g
  have hs : (∑ r ∈ N, g (ruler v u r)) = ∑ a ∈ chart u v N, g a := by
    rw [chart,Finset.sum_image (ruler_inj huv.symm).injOn]
  rw [request,offer,recolour,stencil_price]
  simp only [scaled_pulse q huv hyz,← Finset.mul_sum]
  rw [hf,hs]
  ring

/-- Equality of physical requests is equality of all eleven
integer coefficients. The common scaling of the roots is nonzero
and the constant-coefficient ambiguity is removed by mass zero. -/
theorem normalized_eq (huv : u ≠ v) (hyz : y ≠ z) (N : Keys) (s t : F) :
    request q N u v y z s = request q N u v y z t ↔
      stencil (chart u v N) (ruler y z s) = stencil (chart u v N) (ruler y z t) := by
  rw [normalized_request q huv hyz,normalized_request q huv hyz]
  have hn := capWave_ne q ((v-u)*y)
  exact ⟨fun h => (price_exact q (spacing_ne huv hyz)
      ((stencil_mass _ _).trans (stencil_mass _ _).symm)).mp (mul_left_cancel₀ hn h),
    fun h => by rw [h]⟩

theorem normalized_first (huv : u ≠ v) (hyz : y ≠ z) (N : Keys) (s : F) :
    request q N u v y z s = 0 ↔ stencil (chart u v N) (ruler y z s) = 0 := by
  rw [normalized_request q huv hyz,mul_eq_zero,or_iff_right (capWave_ne _ _)]
  have he := (stencil_mass (chart u v N) (ruler y z s)).trans (map_zero massAt).symm
  simpa only [map_zero] using price_exact q (spacing_ne huv hyz) he

theorem normalized_second (huv : u ≠ v) (hyz : y ≠ z) (N : Keys) (s : F) :
    request q N u v y z s = 2*pulseAt q u y z v ↔
      stencil (chart u v N) (ruler y z s) = secondThreshold := by
  rw [normalized_request q huv hyz,scaled_hole]
  have he := (stencil_mass (chart u v N) (ruler y z s)).trans second_mass.symm
  exact ⟨fun h => (price_exact q (spacing_ne huv hyz) he).mp
    (mul_left_cancel₀ (capWave_ne _ _) h),fun h => by rw [h]⟩

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
