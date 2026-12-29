module

import Cyc22IntegralDual
public import Cyc22PaleyBandSixUpperTables
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

/-- Interpolate on exactly the given keys. In particular, this also
works for one sign class at a common site of the two layers. -/
theorem recover {Z : Keys} {n : ℕ} (hz : Z.card = n) (w : ℕ → F)
    (h : ∀ x ∈ Z, ∑ i ∈ Finset.range n, w i * x ^ i = 0) :
    ∀ i < n, w i = 0 := by
  obtain ⟨u⟩ := integral_dual Z
  intro r hr
  have e : w r * (u.D : F) = 0 := by
    calc
      _ = ∑ i ∈ Finset.range n, w i * moment u r i := by
        rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)]
        · rw [moment_low u (r := r) (n := r) (by omega) (by omega),ite_eq_left rfl]
        · intro i hi hne
          have hi' := Finset.mem_range.mp hi
          rw [moment_low u (r := r) (n := i) (by omega) (by omega),
            ite_eq_right (Ne.symm hne),mul_zero]
      _ = ∑ x ∈ Z, (u.mu r x : F) * (∑ i ∈ Finset.range n, w i * x ^ i) := by
        simp only [moment,Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = 0 := Finset.sum_eq_zero fun x hx => by rw [h x hx,mul_zero]
  exact (mul_eq_zero.mp e).resolve_right u.unit

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
