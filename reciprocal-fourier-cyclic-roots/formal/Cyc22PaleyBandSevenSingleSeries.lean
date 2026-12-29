module

public import Cyc22PaleyBandSevenSingleLambda
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.NatAntidiagonal

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

open Polynomial IntegralJet

variable {K H N : Keys} {u : IntegralDual K} {b : F[X]} {v : ↥H → F[X]}

/-- Selected coefficient of a normalized dual row. -/
@[expose] def amp (u : IntegralDual K) (r j : ℕ) : F := (normalRow u r 1).coeff j

theorem amp_eq {r j : ℕ} (hr : r < K.card) (hj : r+j < 11) :
    amp u r j = (r.factorial:F)/(r+j).factorial *
      (moment u r (r+j) / (u.D:F)) := by
  rw [amp,row_jet u hr _ j hj,one_pow,mul_one]

theorem amp_zero {r : ℕ} (hr : r < K.card) : amp u r 0 = 1 := by
  rw [amp,row_origin u hr,one_pow]

theorem amp_gap {r j : ℕ} (hj : 0 < j) (hr : r+j < K.card) : amp u r j = 0 :=
  row_gap u hj hr 1

theorem single_term {r j : ℕ} (hr : r < K.card) (hj : r+j < 11) (t : F) (w : F[X]) :
    (normalRow u r t*w).coeff j =
      ∑ i ∈ Finset.range (j+1), amp u r i * (t^(r+i)*w.coeff (j-i)) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : r+i < 11 := by have h' := Finset.mem_range.mp hi; omega
  change (normalRow u r t).coeff i*w.coeff (j-i) = _
  rw [amp_eq hr h,row_jet u hr t i h,mul_assoc]

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
