module

public import Cyc22DigitsLabelCentralFlatMarkedOut
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable (q : C22ProjectiveRoot) {N : Keys} {u v y z : F}

theorem hole_plus (m : Marks u v N) (y z : F) (τ : ℂ) :
    v ∈ live (plusDemand q u v y z N τ) ↔ τ ≠ 0 := by
  rw [live_mem,plusDemand,offerMinor,(at_hole q m.vn _ τ).1]
  exact ⟨fun hn e => hn (by rw [e,mul_zero]),
    fun hn => mul_ne_zero (by norm_num : (11 : ℂ) ≠ 0) hn⟩

theorem hole_minus (m : Marks u v N) (y z : F) (τ : ℂ) :
    v ∈ live (minusDemand q u v y z N τ) ↔ τ ≠ 2 * pulseAt q u y z v := by
  rw [live_mem,minusDemand,offerMinor,(at_hole q m.vn _ τ).2]
  exact ⟨fun hn e => hn (by rw [e,sub_self,mul_zero]),
    fun hn => mul_ne_zero (by norm_num : (11 : ℂ) ≠ 0) (sub_ne_zero.mpr hn)⟩

theorem bright_hole (m : Marks u v N) : v ∈ (dark u N)ᶜ :=
  Finset.mem_compl.mpr fun e => (Finset.mem_insert.mp e).elim m.apart.symm m.vn

open Classical in
theorem exact_plus (m : Marks u v N) (hyz : y ≠ z) (τ : ℂ) :
    live (plusDemand q u v y z N τ) = if τ = 0 then N else insert v N := by
  classical
  ext r
  by_cases hr : r = v
  · rw [hr,hole_plus q m]
    by_cases h : τ = 0
    · rw [ite_eq_left h]
      exact iff_of_false (fun hn => hn h) m.vn
    · rw [ite_eq_right h]
      exact iff_of_true h (Finset.mem_insert_self _ _)
  · rw [away_plus q m hyz τ hr]
    split
    · exact Iff.rfl
    · rw [Finset.mem_insert,or_iff_right hr]

open Classical in
theorem exact_minus (m : Marks u v N) (hyz : y ≠ z) (τ : ℂ) :
    live (minusDemand q u v y z N τ) =
      if τ = 2 * pulseAt q u y z v then ((dark u N)ᶜ).erase v else (dark u N)ᶜ := by
  classical
  ext r
  by_cases hr : r = v
  · rw [hr,hole_minus q m]
    by_cases h : τ = 2 * pulseAt q u y z v
    · rw [ite_eq_left h]
      exact iff_of_false (fun hn => hn h) (Finset.notMem_erase _ _)
    · rw [ite_eq_right h]
      exact iff_of_true h (bright_hole m)
  · rw [away_minus q (u := u) (N := N) hyz τ hr]
    split
    · rw [Finset.mem_erase,and_iff_right hr]
    · exact Iff.rfl

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
