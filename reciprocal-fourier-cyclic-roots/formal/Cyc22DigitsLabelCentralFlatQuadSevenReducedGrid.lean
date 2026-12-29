module

public import Cyc22DigitsLabelCentralFlatQuadSevenResidues

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

open Sixth

/-- The coefficient of the reduced Fourier block, in ascending
monomial order on the frequency side. -/
abbrev element (A B : Triple) (i j : Fin 4) (n : ℕ) : F :=
  (j.val.factorial : F) / ((j.val+n).factorial : F) *
    residue A (j.val+n) j * residue B (j.val+n) i

/-- Reduced matrix formed by packing the entry coefficients. -/
abbrev reducedGrid (A B : Triple) : Grid Series :=
  Matrix.of fun i j => packet (element A B i j)

theorem packet_all (g : ℕ → F) (n : ℕ) :
    (packet g).coeff n = if n ≤ 6 then g n else 0 := by
  by_cases h : n ≤ 6
  · rw [ite_eq_left h,packet_get _ h]
  rw [ite_eq_right h,packet,Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  exact Polynomial.coeff_monomial_of_ne _ (by omega)

theorem reduce_at {x : Row F} {y : Quartet} (hx : mass x = 0)
    (hy : Separated y) (hm : mass (slots y) = 0) (i j : Fin 4) (n : ℕ) (hn : n ≤ 6) :
    fraction y j n * x i^(j.val+n) =
      ∑ k : Fin 4, x i ^ k.val * element (moments (slots y)) (moments x) k j n := by
  have hj := j.isLt
  have hg : j.val+n ≤ 9 := by omega
  rw [fraction,read_residue hy hm _ _ hg,power_residue hx i _ hg,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold element
  simp only [div_eq_mul_inv]
  ring

theorem grid_factor {x : Row F} {y : Quartet} (hx : mass x = 0)
    (hy : Separated y) (hm : mass (slots y) = 0) :
    localGrid x y =
      (Polynomial.C : F →+* Series).mapMatrix (Matrix.vandermonde x) *
        reducedGrid (moments (slots y)) (moments x) := by
  apply Matrix.ext
  intro i j
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  rw [localGrid,Matrix.of_apply,localEntry,packet_all,Matrix.mul_apply,
    Polynomial.finsetSum_coeff]
  change _ = ∑ k : Fin 4, (Polynomial.C (x i ^ k.val) *
    packet (element (moments (slots y)) (moments x) k j)).coeff n
  by_cases hn : n ≤ 6
  · simp only [Polynomial.coeff_C_mul,packet_all,ite_eq_left hn]
    exact reduce_at hx hy hm i j n hn
  simp only [Polynomial.coeff_C_mul,packet_all,ite_eq_right hn,mul_zero,Finset.sum_const_zero]

theorem det_factor {x : Row F} {y : Quartet} (hx : mass x = 0)
    (hy : Separated y) (hm : mass (slots y) = 0) :
    (localGrid x y).det =
      Polynomial.C (vand x) * (reducedGrid (moments (slots y)) (moments x)).det := by
  rw [grid_factor hx hy hm,Matrix.det_mul,← RingHom.map_det,vand_det]

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
